import ASQCI.Advantage.Theorem2

/-!
# Corollary 2: advantage of pooled ASQD over single-circuit SQD

Abstract form of Corollary 2.  The diagonalization set `S` is an arbitrary random finite set
(depending on the sampled dataset and on any recovery randomness), modeled on a finite probability
space `FinProb Ω`.  Lemma 2 bounds the energy of every nonempty set by its omitted ground-state
weight, so `W M_pool < Δ M_j` gives `E[E_p^ASQD] < E[E_j^{single,SQD}]` without any independence
assumption (`corollary2`, `corollary2_min`).
-/

open Finset

namespace ASQCI
namespace Advantage
namespace Corollary2

/-- A finite probability space (raw sampling together with any recovery randomness). -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {Ω : Type*} [Fintype Ω]

/-- Expectation on a finite probability space. -/
noncomputable def FinProb.E (π : FinProb Ω) (X : Ω → ℝ) : ℝ := ∑ ω, π.w ω * X ω

/-- Expected omitted ground-state probability of a random (dataset- and recovery-dependent)
diagonalization set `S : Ω → Finset Z`. -/
noncomputable def Momit (P : Setting Z) (π : FinProb Ω) (S : Ω → Finset Z) : ℝ :=
  π.E (fun ω => ∑ z ∈ (S ω)ᶜ, P.mu z)

/-- Expectation on a finite probability space is monotone. -/
lemma E_mono (π : FinProb Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : π.E X ≤ π.E Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (π.nonneg ω)

/-- Expectation on a finite probability space is affine. -/
lemma E_affine (π : FinProb Ω) (a b : ℝ) (X : Ω → ℝ) :
    π.E (fun ω => a + b * X ω) = a + b * π.E X := by
  unfold FinProb.E
  have : ∀ ω, π.w ω * (a + b * X ω) = a * π.w ω + b * (π.w ω * X ω) := fun ω => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, π.sum_one, mul_one]

/-- Upper bound: `E[E(S)] ≤ E0 + W · E[omitted weight]`, for any random nonempty set. -/
theorem energy_le (P : Setting Z) [Nontrivial Z] (π : FinProb Ω) (S : Ω → Finset Z)
    (hS : ∀ ω, (S ω).Nonempty) :
    π.E (fun ω => ES P.H (S ω)) ≤ P.E0 + P.width * Momit P π S := by
  unfold Momit
  rw [← E_affine]
  exact E_mono π fun ω => by have := P.lemma2_upper (hS ω); linarith

/-- Lower bound: `E0 + Δ · E[omitted weight] ≤ E[E(S)]`. -/
theorem energy_ge (P : Setting Z) [Nontrivial Z] (π : FinProb Ω) (S : Ω → Finset Z)
    (hS : ∀ ω, (S ω).Nonempty) :
    P.E0 + P.gap * Momit P π S ≤ π.E (fun ω => ES P.H (S ω)) := by
  unfold Momit
  rw [← E_affine]
  exact E_mono π fun ω => by have := P.lemma2_lower (hS ω); linarith

/-- **Corollary 2 (ASQD advantage), abstract form.** `πp, Sp` : pooled ASQD (raw samples of all
circuits plus arbitrary, possibly dataset-dependent and random, recovery); for each `j`,
`πj j, Sj j` : single-circuit SQD with the same total raw shots. No independence is assumed.
If `W M_pool < Δ M_j` then `E[E_p^ASQD] < E[E_j^single,SQD]`. -/
theorem corollary2 {ι : Type*} {Ωj : ι → Type*} [∀ j, Fintype (Ωj j)]
    (P : Setting Z) [Nontrivial Z]
    (πp : FinProb Ω) (Sp : Ω → Finset Z) (hSp : ∀ ω, (Sp ω).Nonempty)
    (πj : ∀ j, FinProb (Ωj j)) (Sj : ∀ j, Ωj j → Finset Z) (hSj : ∀ j ω, (Sj j ω).Nonempty)
    (j : ι) (hcond : P.width * Momit P πp Sp < P.gap * Momit P (πj j) (Sj j)) :
    πp.E (fun ω => ES P.H (Sp ω)) < (πj j).E (fun ω => ES P.H (Sj j ω)) := by
  have h1 := energy_le P πp Sp hSp
  have h2 := energy_ge P (πj j) (Sj j) (hSj j)
  linarith

/-- Min form, as in the paper: `W M_pool < Δ min_j M_j` gives `E[E_p] < min_j E[E_j]`. -/
theorem corollary2_min {ι : Type*} [Fintype ι] [Nonempty ι] {Ωj : ι → Type*} [∀ j, Fintype (Ωj j)]
    (P : Setting Z) [Nontrivial Z]
    (πp : FinProb Ω) (Sp : Ω → Finset Z) (hSp : ∀ ω, (Sp ω).Nonempty)
    (πj : ∀ j, FinProb (Ωj j)) (Sj : ∀ j, Ωj j → Finset Z) (hSj : ∀ j ω, (Sj j ω).Nonempty)
    (hcond : P.width * Momit P πp Sp
      < P.gap * Finset.univ.inf' Finset.univ_nonempty (fun j => Momit P (πj j) (Sj j))) :
    πp.E (fun ω => ES P.H (Sp ω)) <
      Finset.univ.inf' Finset.univ_nonempty (fun j => (πj j).E (fun ω => ES P.H (Sj j ω))) := by
  rw [Finset.lt_inf'_iff]
  intro j _
  refine corollary2 P πp Sp hSp πj Sj hSj j (hcond.trans_le ?_)
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) P.gap_pos.le

end Corollary2
end Advantage
end ASQCI
