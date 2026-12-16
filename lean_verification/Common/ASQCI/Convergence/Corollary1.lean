import Mathlib
import ASQCI.Convergence.Theorem1
import ASQCI.Core.Bridge

open scoped InnerProductSpace ComplexOrder
open Finset Filter

/-!
# Corollary 1: convergence of pooled ASQD

The ASQD diagonalization space `D` contains the ASQCI space `retained S0 ω`, so by the Rayleigh-Ritz
principle `0 ≤ E^ASQD - E0 ≤ E^ASQCI - E0` realization by realization (`sandwich`).  The Theorem 1
expectation bound and the `O(e^{-cp} + 1/p)` rate therefore transfer to ASQD (`asqd_expected_error_bound`,
`asqd_bigO`), and so does almost-sure convergence (`asqd_tendsto_of_asqci`, `asqd_ae_tendsto`; the
a.s. statement itself is `Corollary1Final.asqd_almost_sure_convergence` in Convergence/Corollary1Final.lean).
-/

namespace ASQCI
namespace Corollary1
open Shots

/-- Rayleigh–Ritz sandwich for one realization: if the ASQD space `D` contains the ASQCI space
`retained S0 ω`, then `0 ≤ E^ASQD - E0 ≤ E^ASQCI - E0`. -/
lemma sandwich {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z] (P : Setting Z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} (S0 : Finset Z) (hS0 : S0.Nonempty)
    (ω : Omega Z N) (D : Finset Z) (hD : retained S0 ω ⊆ D) :
    0 ≤ ES P.H D - P.E0 ∧ ES P.H D - P.E0 ≤ ES P.H (retained S0 ω) - P.E0 := by
  have hne : (retained S0 ω).Nonempty := hS0.mono (subset_retained S0 ω)
  refine ⟨sub_nonneg.mpr (P.E0_le_ES (hne.mono hD)), ?_⟩
  have := ES_anti P.herm hne hD
  linarith

/-- Expectation of the ASQD error is nonnegative and at most the ASQCI one, for any
(realization-dependent) ASQD space `D ω ⊇ retained S0 ω`. -/
lemma expect_le {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z] (P : Setting Z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ShotModel Z ι) (N : ι → ℕ)
    (S0 : Finset Z) (hS0 : S0.Nonempty) (D : Omega Z N → Finset Z)
    (hD : ∀ ω, retained S0 ω ⊆ D ω) :
    0 ≤ Shots.expect M N (fun ω => ES P.H (D ω) - P.E0) ∧
    Shots.expect M N (fun ω => ES P.H (D ω) - P.E0)
      ≤ Shots.expect M N (fun ω => ES P.H (retained S0 ω) - P.E0) := by
  have hw : ∀ ω : Omega Z N, 0 ≤ weight M N ω := fun ω =>
    Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _
  unfold Shots.expect
  constructor
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (sandwich P S0 hS0 ω _ (hD ω)).1
  · exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sandwich P S0 hS0 ω _ (hD ω)).2 (hw ω)

open Adapt in
/-- Explicit bound for ASQD (every `p ≥ 1`): same right-hand side as Theorem 1. -/
theorem asqd_expected_error_bound
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}
    (R : Run P pool Λ ψ0 p) {κ : ℝ} (hκ : R.PoolCondition κ)
    (hlt : Ecirc P ψ0 (R.C 0) < P.E1) (hp : 1 ≤ p)
    (M : ShotModel Z (Fin p)) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → j ≤ p → Fmin ≤ F j)
    (hq : ∀ (i : Fin p) (z : Z), F (i.val + 1) * ‖(R.C (i.val + 1) ψ0) z‖ ^ 2 ≤ q M i z)
    (D : Omega Z (fun _ : Fin p => N) → Finset Z) (hD : ∀ ω, retained S0 ω ⊆ D ω) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (D ω) - P.E0) ≤
      4 * P.width * ((univ.filter (fun z => P.g z ≠ 0)).card : ℝ) / (Real.exp 1 * N * Fmin * p)
      + 4 * P.width * (Ecirc P ψ0 (R.C 0) - P.E0) / P.gap *
          Real.exp (-(κ * (P.E1 - Ecirc P ψ0 (R.C 0)) / (2 * Λ) * p)) :=
  (expect_le P M _ S0 hS0 D hD).2.trans
    (Theorem1.expected_error_bound R hκ hlt hp M N hN S0 hS0 F Fmin hFmin hF hq)

open Adapt Asymptotics in
/-- **Corollary 1, `O(e^{-cp}+1/p)` form** for ASQD (family of runs, as in `Theorem1.theorem1_bigO`). -/
theorem asqd_bigO
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ∀ p : ℕ, ShotModel Z (Fin p)) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q (M p) i z)
    (D : ∀ p : ℕ, Omega Z (fun _ : Fin p => N) → Finset Z) (hD : ∀ p ω, retained S0 ω ⊆ D p ω) :
    (fun p : ℕ => Shots.expect (M p) (fun _ => N) (fun ω => ES P.H (D p ω) - P.E0))
      =O[atTop] (fun p : ℕ => Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p)) + 1 / (p : ℝ)) := by
  have h1 := Theorem1.theorem1_bigO R hκ Einit hEinit hlt M N hN S0 hS0 F Fmin hFmin hF hq
  refine Asymptotics.IsBigO.trans ?_ h1
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  obtain ⟨h0, hle⟩ := expect_le P (M p) (fun _ => N) S0 hS0 (D p) (hD p)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle), one_mul]
  exact hle

/-- Almost-sure part, deterministic core: along any realization (a sequence of ASQD/ASQCI energies)
with `0 ≤ E^ASQD_p - E0 ≤ E^ASQCI_p - E0` and `E^ASQCI_p → E0`, also `E^ASQD_p → E0`.
Combined with the (pointwise) `sandwich` lemma, a.s. convergence of ASQD follows from a.s. convergence
of ASQCI (`Theorem1Ae.almost_sure_convergence`, Convergence/Theorem1AlmostSure.lean) on the same probability space. -/
lemma asqd_tendsto_of_asqci (E0 : ℝ) (a b : ℕ → ℝ)
    (h : ∀ p, E0 ≤ a p ∧ a p ≤ b p) (hb : Tendsto b atTop (nhds E0)) :
    Tendsto a atTop (nhds E0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun p => (h p).1) (fun p => (h p).2)

/-- Measure-theoretic form: on any probability space carrying a coupled sequence of ASQCI and ASQD
energies satisfying the Rayleigh–Ritz sandwich surely, a.s. ASQCI convergence implies a.s. ASQD convergence. -/
lemma asqd_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (E0 : ℝ) (a b : ℕ → Ω → ℝ)
    (h : ∀ p ω, E0 ≤ a p ω ∧ a p ω ≤ b p ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun p => b p ω) atTop (nhds E0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun p => a p ω) atTop (nhds E0) :=
  hb.mono fun ω hω => asqd_tendsto_of_asqci E0 _ _ (fun p => h p ω) hω

end Corollary1
end ASQCI
