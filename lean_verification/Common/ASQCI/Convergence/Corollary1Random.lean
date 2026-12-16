import Mathlib
import ASQCI.Convergence.Corollary1Final
import ASQCI.Advantage.Corollary2

open Finset Filter MeasureTheory ASQCI.Adapt ASQCI.Shots

/-!
# Corollary 1 with randomized recovery

Variants of Corollary 1 in which the ASQD space `D p ω ρ` also depends on recovery randomness `ρ`
(a finite probability space `FinProb`), with no independence assumption beyond the Rayleigh-Ritz
containment `retained S0 ω ⊆ D p ω ρ`: the `O(e^{-cp} + 1/p)` bound for the expected error
(`asqd_bigO_random`) and almost-sure convergence for every sequence of recovery outcomes
(`asqd_almost_sure_random`).
-/

namespace ASQCI
namespace Corollary1Random
open Advantage.Corollary2 Theorem1Ae

/-- The expectation of a constant on a finite probability space is that constant. -/
lemma E_const {Ω : Type*} [Fintype Ω] (π : FinProb Ω) (c : ℝ) : π.E (fun _ => c) = c := by
  unfold FinProb.E
  rw [← Finset.sum_mul, π.sum_one, one_mul]

/-- Rayleigh-Ritz sandwich after averaging over the recovery randomness, for fixed raw samples `ω`. -/
lemma inner_sandwich {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z] (P : Setting Z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} (S0 : Finset Z) (hS0 : S0.Nonempty)
    (ω : Omega Z N) {Ωr : Type*} [Fintype Ωr] (π : FinProb Ωr) (D : Ωr → Finset Z)
    (hD : ∀ ρ, retained S0 ω ⊆ D ρ) :
    0 ≤ π.E (fun ρ => ES P.H (D ρ) - P.E0) ∧
      π.E (fun ρ => ES P.H (D ρ) - P.E0) ≤ ES P.H (retained S0 ω) - P.E0 := by
  have h := fun ρ => Corollary1.sandwich P S0 hS0 ω (D ρ) (hD ρ)
  constructor
  · have := E_mono π (X := fun _ => (0:ℝ)) (Y := fun ρ => ES P.H (D ρ) - P.E0) (fun ρ => (h ρ).1)
    rwa [E_const] at this
  · have := E_mono π (Y := fun _ => ES P.H (retained S0 ω) - P.E0)
      (X := fun ρ => ES P.H (D ρ) - P.E0) (fun ρ => (h ρ).2)
    rwa [E_const] at this

/-- **Corollary 1, expectation part, with randomized recovery**: the ASQD space `D p ω ρ` may depend on the raw
samples `ω` and on independent recovery randomness `ρ ~ πr p`; it contains the ASQCI retained set. -/
theorem asqd_bigO_random
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ∀ p : ℕ, ShotModel Z (Fin p)) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q (M p) i z)
    {Ωr : ℕ → Type} [∀ p, Fintype (Ωr p)] (πr : ∀ p, FinProb (Ωr p))
    (D : ∀ p : ℕ, Omega Z (fun _ : Fin p => N) → Ωr p → Finset Z)
    (hD : ∀ p ω ρ, retained S0 ω ⊆ D p ω ρ) :
    (fun p : ℕ => ∑ ω, weight (M p) (fun _ => N) ω * (πr p).E (fun ρ => ES P.H (D p ω ρ) - P.E0))
      =O[atTop] (fun p : ℕ => Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p)) + 1 / (p : ℝ)) := by
  have h1 := Corollary1.asqd_bigO R hκ Einit hEinit hlt M N hN S0 hS0 F Fmin hFmin hF hq
    (fun p ω => retained S0 ω) (fun p ω => Finset.Subset.refl _)
  refine Asymptotics.IsBigO.trans ?_ h1
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  have hw : ∀ ω : Omega Z (fun _ : Fin p => N), 0 ≤ weight (M p) (fun _ => N) ω := fun ω =>
    Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => (M p).nonneg _ _
  have h0 : 0 ≤ ∑ ω, weight (M p) (fun _ => N) ω * (πr p).E (fun ρ => ES P.H (D p ω ρ) - P.E0) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (inner_sandwich P S0 hS0 ω (πr p) (D p ω) (hD p ω)).1
  have hle : ∑ ω, weight (M p) (fun _ => N) ω * (πr p).E (fun ρ => ES P.H (D p ω ρ) - P.E0)
      ≤ Shots.expect (M p) (fun _ => N) (fun ω => ES P.H (retained S0 ω) - P.E0) :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (inner_sandwich P S0 hS0 ω (πr p) (D p ω) (hD p ω)).2 (hw ω)
  have h0' := (Corollary1.expect_le P (M p) (fun _ => N) S0 hS0 (fun ω => retained S0 ω)
    (fun ω => Finset.Subset.refl _)).1
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h0', one_mul]
  exact hle

/-- **Corollary 1, almost-sure part, with randomized recovery**: for almost every infinite sequence of raw shots,
`E_p^ASQD → E_0` for EVERY sequence of recovery outcomes. -/
theorem asqd_almost_sure_random
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ShotModel Z ℕ) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q M i.val z)
    {Ωr : ℕ → Type} (D : ∀ p : ℕ, (ℕ → Fin N → Option Z) → Ωr p → Finset Z)
    (hD : ∀ p ω ρ, retained S0 (restrictRun p ω) ⊆ D p ω ρ) :
    ∀ᵐ ω ∂(runMeasure M N), ∀ ρ : ∀ p, Ωr p,
      Tendsto (fun p : ℕ => ES P.H (D p ω (ρ p))) atTop (nhds P.E0) := by
  have : Nonempty Z := ⟨hS0.choose⟩
  have hae := almost_sure_convergence R hκ Einit hEinit hlt M N hN S0 hS0 F Fmin hFmin hF hq
  filter_upwards [hae] with ω hω ρ
  refine Corollary1.asqd_tendsto_of_asqci P.E0 _ (fun p => ES P.H (retained S0 (restrictRun p ω))) ?_ hω
  intro p
  have := Corollary1.sandwich P S0 hS0 (restrictRun p ω) (D p ω (ρ p)) (hD p ω (ρ p))
  constructor <;> linarith [this.1, this.2]

end Corollary1Random
end ASQCI
