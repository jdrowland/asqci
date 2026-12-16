import ASQCI.Core.Bridge
import ASQCI.Spectral.EnergyOmittedWeight
import ASQCI.Sampling.Shots

/-!
# Theorem 2: advantage of pooled ASQCI over single-circuit QSCI

The pooled ASQCI set is `S_0 ∪ {valid observed configurations}` (`Shots.retained`).  Combining the
Rayleigh-Ritz energy bounds of Lemma 2 (`Setting.lemma2_upper`, `Setting.lemma2_lower`) with the
expected omitted weights `Shots.Mpool` (pooled) and its single-circuit analogue gives
`E[E_p^ASQCI] < E[E_j^{single,QSCI}]` whenever `W M_pool < Δ M_j^{single}`.
This file contains `theorem2` (per circuit `j`) and `theorem2_min` (the paper's min form).
-/

open Finset

namespace ASQCI
namespace Advantage
variable {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]

omit [DecidableEq Z] in
/-- Expectation is monotone. -/
lemma expect_mono (M : Shots.ShotModel Z ι) (N : ι → ℕ) {X Y : Shots.Omega Z N → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) : Shots.expect M N X ≤ Shots.expect M N Y := by
  unfold Shots.expect
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ?_
  exact Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _

omit [DecidableEq Z] in
/-- The expectation of a constant is that constant. -/
lemma expect_const (M : Shots.ShotModel Z ι) (N : ι → ℕ) (c : ℝ) :
    Shots.expect M N (fun _ => c) = c := by
  have h := Shots.expect_one M N
  unfold Shots.expect at h ⊢
  simp only [mul_one] at h
  simp_rw [mul_comm _ c]
  rw [← Finset.mul_sum, h, mul_one]

/-- `Shots.omittedOf` is the sum of `mu` over the complement. -/
lemma omittedOf_eq_compl (mu : Z → ℝ) (T : Finset Z) :
    Shots.omittedOf mu T = ∑ z ∈ Tᶜ, mu z := by
  unfold Shots.omittedOf
  rw [Finset.sum_ite]
  simp [Finset.compl_eq_univ_sdiff, Finset.filter_not]

omit [DecidableEq Z] in
/-- Expectation is affine: `E[a + b X] = a + b E[X]`. -/
lemma expect_affine (M : Shots.ShotModel Z ι) (N : ι → ℕ) (a b : ℝ) (X : Shots.Omega Z N → ℝ) :
    Shots.expect M N (fun ω => a + b * X ω) = a + b * Shots.expect M N X := by
  have h := Shots.expect_one M N
  unfold Shots.expect at h ⊢
  simp only [mul_one] at h
  have : ∀ ω, Shots.weight M N ω * (a + b * X ω)
      = a * Shots.weight M N ω + b * (Shots.weight M N ω * X ω) := fun ω => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h, mul_one]

/-- Upper bound for the expected pooled ASQCI energy, `E_p = E(S_p)` with
`S_p = S0 ∪ {valid observed configurations}`: `E[E_p] ≤ E0 + W · M_pool`. -/
theorem pooled_energy_le (P : Setting Z) [Nontrivial Z] (M : Shots.ShotModel Z ι) (N : ι → ℕ)
    {S0 : Finset Z} (hS0 : S0.Nonempty) :
    Shots.expect M N (fun ω => ES P.H (Shots.retained S0 ω))
      ≤ P.E0 + P.width * Shots.Mpool M N S0 P.mu := by
  rw [← Shots.expect_omitted, ← expect_affine]
  refine expect_mono M N fun ω => ?_
  have := (P.lemma2_upper (S := Shots.retained S0 ω) (hS0.mono (Shots.subset_retained S0 ω)))
  rw [omittedOf_eq_compl]
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Lower bound for the single-circuit QSCI expected energy, from Lemma 2 and the single-circuit
expected omitted weight. -/
theorem single_energy_ge (P : Setting Z) [Nontrivial Z] (M : Shots.ShotModel Z ι) (j : ι)
    (Ntot : ℕ) {S0 : Finset Z} (hS0 : S0.Nonempty) :
    P.E0 + P.gap * ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M j z) ^ Ntot
      ≤ Shots.expect (M.single j) (fun _ : Unit => Ntot)
          (fun ω => ES P.H (Shots.retained S0 ω)) := by
  rw [← Shots.expect_omitted_single M j Ntot S0 P.mu, ← expect_affine]
  refine expect_mono _ _ fun ω => ?_
  have := (P.lemma2_lower (S := Shots.retained S0 ω) (hS0.mono (Shots.subset_retained S0 ω)))
  rw [omittedOf_eq_compl]
  linarith

/-- **Theorem 2 (ASQCI advantage).** For every `j`, `E[E_p^ASQCI] < E[E_j^single,QSCI]`
(`N_tot = ∑ N_j`), provided `W M_pool < Δ M_j^single` for that `j`. -/
theorem theorem2 (P : Setting Z) [Nontrivial Z] (M : Shots.ShotModel Z ι) (N : ι → ℕ)
    {S0 : Finset Z} (hS0 : S0.Nonempty)
    (hcond : ∀ j, P.width * Shots.Mpool M N S0 P.mu
      < P.gap * ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, N i)) (j : ι) :
    Shots.expect M N (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single j) (fun _ : Unit => ∑ i, N i)
          (fun ω => ES P.H (Shots.retained S0 ω)) := by
  have h1 := pooled_energy_le P M N hS0
  have h2 := single_energy_ge P M j (∑ i, N i) hS0
  have h3 := hcond j
  linarith

/-- Min form: with `ι` nonempty, `W M_pool < Δ min_j M_j^single` gives the strict advantage
over every `j` (hence over the min of the expected energies). -/
theorem theorem2_min (P : Setting Z) [Nontrivial Z] [Nonempty ι] (M : Shots.ShotModel Z ι)
    (N : ι → ℕ) {S0 : Finset Z} (hS0 : S0.Nonempty)
    (hcond : P.width * Shots.Mpool M N S0 P.mu
      < P.gap * Finset.univ.inf' Finset.univ_nonempty
          (fun j => ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, N i))) :
    Shots.expect M N (fun ω => ES P.H (Shots.retained S0 ω))
      < Finset.univ.inf' Finset.univ_nonempty (fun j =>
          Shots.expect (M.single j) (fun _ : Unit => ∑ i, N i)
            (fun ω => ES P.H (Shots.retained S0 ω))) := by
  rw [Finset.lt_inf'_iff]
  intro j _
  refine theorem2 P M N hS0 (fun k => ?_) j
  refine hcond.trans_le ?_
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) P.gap_pos.le

end Advantage
end ASQCI
