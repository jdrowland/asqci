import ASQCI.Advantage.Corollary2

/-!
# Configuration recovery under noiseless sampling

Sec. 2.2: configuration recovery identifies sampled bitstrings with incorrect particle numbers and flips
bits to recover the correct particle number.  An ASQD set is modeled here as any (random) set that keeps
`S_0` and every valid observed configuration, and adds configurations only through invalid shots: if every
shot is valid, it equals the ASQCI retained set.  Under noiseless sampling (`P j none = 0`) the ASQD
quantities of Corollary 2 therefore equal the ASQCI quantities of Theorem 2, so the advantage condition of
Theorem 2 implies that of Corollary 2 and its conclusion (`corollary2_of_noiseless`).
-/

open Finset

namespace ASQCI
namespace Advantage
namespace Recovery

open Corollary2

variable {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]

/-- An ASQD diagonalization set built from raw outcomes `ω` and recovery randomness `ρ`. -/
structure Scheme (Z : Type*) [Fintype Z] [DecidableEq Z] {ι : Type*} [Fintype ι] (N : ι → ℕ) (S0 : Finset Z)
    (Ωr : Type*) where
  set : Shots.Omega Z N → Ωr → Finset Z
  /-- the initial set is always kept (Algorithm 1: `S_j ← S_{j-1} ∪ B_j`) -/
  keeps_S0 : ∀ ω ρ, S0 ⊆ set ω ρ
  /-- recovery only acts on invalid bitstrings: with no invalid shot, the set is the ASQCI retained set -/
  only_invalid : ∀ ω ρ, (∀ j i, ω j i ≠ none) → set ω ρ = Shots.retained S0 ω

/-- joint law of raw shots and recovery randomness -/
noncomputable def joint (M : Shots.ShotModel Z ι) (N : ι → ℕ) {Ωr : Type*} [Fintype Ωr]
    (πr : FinProb Ωr) : FinProb (Shots.Omega Z N × Ωr) where
  w x := Shots.weight M N x.1 * πr.w x.2
  nonneg x := mul_nonneg (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _)
    (πr.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, πr.sum_one, mul_one]
    have := Shots.expect_one M N
    unfold Shots.expect at this
    simpa using this

omit [Fintype Z] [DecidableEq Z] [DecidableEq ι] in
/-- Under noiseless sampling every outcome of positive weight has only valid shots. -/
lemma valid_of_weight_ne_zero (M : Shots.ShotModel Z ι) (N : ι → ℕ) (hM : ∀ j, M.P j none = 0)
    {ω : Shots.Omega Z N} (hw : Shots.weight M N ω ≠ 0) : ∀ j i, ω j i ≠ none := by
  intro j i h
  apply hw
  unfold Shots.weight
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, hM j]))

/-- Under noiseless sampling, any statistic of the ASQD set has the same expectation as for ASQCI. -/
theorem joint_E_eq (M : Shots.ShotModel Z ι) (N : ι → ℕ) (hM : ∀ j, M.P j none = 0) {S0 : Finset Z}
    {Ωr : Type*} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme Z N S0 Ωr) (f : Finset Z → ℝ) :
    (joint M N πr).E (fun x => f (A.set x.1 x.2)) = Shots.expect M N (fun ω => f (Shots.retained S0 ω)) := by
  unfold FinProb.E joint Shots.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hw : Shots.weight M N ω = 0
  · simp [hw]
  · have hv := valid_of_weight_ne_zero M N hM hw
    simp_rw [A.only_invalid ω _ hv, mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, πr.sum_one, one_mul]

/-- **Noiseless ASQD = ASQCI.** If every shot is valid, Theorem 2's advantage condition (per circuit)
gives Corollary 2's advantage condition and Corollary 2's conclusion, for any recovery schemes. -/
theorem corollary2_of_noiseless (P : Setting Z) [Nontrivial Z] [Nonempty ι] (M : Shots.ShotModel Z ι)
    (N : ι → ℕ) (hM : ∀ j, M.P j none = 0) {S0 : Finset Z} (hS0 : S0.Nonempty)
    {Ωr : Type*} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme Z N S0 Ωr)
    {Ωs : ι → Type*} [∀ j, Fintype (Ωs j)] (πs : ∀ j, FinProb (Ωs j))
    (B : ∀ j, Scheme Z (fun _ : Unit => ∑ i, N i) S0 (Ωs j))
    (hcond : ∀ j, P.width * Shots.Mpool M N S0 P.mu
      < P.gap * ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, N i)) :
    -- Corollary 2's advantage condition ...
    P.width * Momit P (joint M N πr) (fun x => A.set x.1 x.2)
      < P.gap * Finset.univ.inf' Finset.univ_nonempty
          (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, N i) (πs j))
            (fun x => (B j).set x.1 x.2)) ∧
    -- ... and its conclusion
    (joint M N πr).E (fun x => ES P.H (A.set x.1 x.2))
      < Finset.univ.inf' Finset.univ_nonempty
          (fun j => (joint (M.single j) (fun _ : Unit => ∑ i, N i) (πs j)).E
            (fun x => ES P.H ((B j).set x.1 x.2))) := by
  have hMs : ∀ j, ∀ k : Unit, (M.single j).P k none = 0 := fun j _ => hM j
  -- Momit of the schemes are the ASQCI omitted weights
  have hA : Momit P (joint M N πr) (fun x => A.set x.1 x.2) = Shots.Mpool M N S0 P.mu := by
    unfold Momit
    rw [joint_E_eq M N hM πr A (fun T => ∑ z ∈ Tᶜ, P.mu z)]
    rw [← Shots.expect_omitted]
    simp_rw [omittedOf_eq_compl]
  have hB : ∀ j, Momit P (joint (M.single j) (fun _ : Unit => ∑ i, N i) (πs j))
      (fun x => (B j).set x.1 x.2) = ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, N i) := by
    intro j
    unfold Momit
    rw [joint_E_eq (M.single j) _ (hMs j) (πs j) (B j) (fun T => ∑ z ∈ Tᶜ, P.mu z)]
    rw [← Shots.expect_omitted_single M j _ S0 P.mu]
    simp_rw [omittedOf_eq_compl]
  have hcond' : P.width * Momit P (joint M N πr) (fun x => A.set x.1 x.2)
      < P.gap * Finset.univ.inf' Finset.univ_nonempty
          (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, N i) (πs j))
            (fun x => (B j).set x.1 x.2)) := by
    rw [hA]
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, N i) (πs j))
        (fun x => (B j).set x.1 x.2))
    rw [hj0, hB j0]
    exact hcond j0
  refine ⟨hcond', ?_⟩
  refine corollary2_min P (joint M N πr) (fun x => A.set x.1 x.2) ?_ (fun j => joint (M.single j) _ (πs j))
    (fun j x => (B j).set x.1 x.2) ?_ hcond'
  · intro x; exact hS0.mono (A.keeps_S0 x.1 x.2)
  · intro j x; exact hS0.mono ((B j).keeps_S0 x.1 x.2)

end Recovery
end Advantage
end ASQCI
