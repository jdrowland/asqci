import Mathlib
import ASQCI.Noise.Proposition3

/-!
# Proposition 3 along an ADAPT trajectory

A trajectory is a family of runs of Algorithm 2 of every length that agree on their common circuits.
`prop3_exists` and `prop3_modified_exists` show that along such a trajectory a threshold index `p⋆`
(with `E_{p⋆}^circ - E0 < Δ²(1-w0)/(8W)`), and then `N⋆`, exist such that the conclusion of
Proposition 3 holds for every `p ≥ max{p⋆, p₁}` and every admissible `N`, for the depolarizing and
the modified channel respectively.
-/

open Finset Filter MeasureTheory ASQCI.Adapt ASQCI.Shots

namespace ASQCI
namespace DepolarizingProp
variable {Z : Type*} [Fintype Z] [DecidableEq Z] (P : Setting Z) [Nontrivial Z]

/-- One ADAPT trajectory: the runs of every length agree on their common circuits -/
def Trajectory {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) : Prop :=
  ∀ p q j, j ≤ p → p ≤ q → (R p).C j = (R q).C j

/-- Common choice of `p⋆` along a trajectory. -/
private lemma choose_pstar {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) (hR : Trajectory P R) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (hlt : Ecirc P ψ0 ((R 0).C 0) < P.E1)
    {S0 : Finset Z} (hw0 : ∑ z ∈ S0, P.mu z < 1) :
    ∃ pstar : ℕ, 1 ≤ pstar ∧
      Ecirc P ψ0 ((R pstar).C pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width) := by
  have hθ : 0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width) := by
    have := P.gap_pos; have := P.width_pos
    have : 0 < 1 - ∑ z ∈ S0, P.mu z := by linarith
    positivity
  obtain ⟨J, hJ1, hJ⟩ := exists_pstar P (R 0) (hκ 0) hlt hθ
  refine ⟨J, hJ1, hJ J (R J) (hκ J) ?_ le_rfl J le_rfl le_rfl⟩
  rw [hR 0 J 0 le_rfl (Nat.zero_le _)]

/-- **Proposition 3 (global depolarizing channel), existence form.** Along an ADAPT trajectory
there are `p⋆` and `N⋆` such that for all `p ≥ max{p⋆, p₁}` and `N⋆ ≤ N ≤ (1-f)(2^n-1) ln 2 / f`,
the expected pooled ASQCI energy is strictly below the single-circuit QSCI energy with `p N` shots. -/
theorem prop3_exists {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) (hR : Trajectory P R) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (hlt : Ecirc P ψ0 ((R 0).C 0) < P.E1)
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ pstar Ns : ℕ, 1 ≤ pstar ∧
      Ecirc P ψ0 ((R pstar).C pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width) ∧
      Ns = Nstar P (betaStar f pstar S0 ((R pstar).C pstar ψ0)) ∧
      ∀ (p N : ℕ) (hp : pstar ≤ p) (hpos : 1 ≤ p), p1 f N ≤ p → Ns ≤ N →
        (N : ℝ) ≤ (1 - f) * ((2 : ℝ) ^ n - 1) * Real.log 2 / f →
        ∀ (M : ShotModel Z ↥(Finset.Icc 1 p)),
          (∀ (j : ↥(Finset.Icc 1 p)) z, q M j z
            = f ^ (j : ℕ) * ‖(R p).C j ψ0 z‖ ^ 2 + (1 - f ^ (j : ℕ)) * (1 / (2 : ℝ) ^ n)) →
          expect M (fun _ => N) (fun ω => ES P.H (retained S0 ω))
            < expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩⟩)
                (fun _ : Unit => p * N) (fun ω => ES P.H (retained S0 ω)) := by
  obtain ⟨ps, h1, hE⟩ := choose_pstar P R hR hκ hlt hw0
  refine ⟨ps, _, h1, hE, rfl, ?_⟩
  intro p N hp hpos hp1 hN hN2 M hq
  have hC : (R p).C ps = (R ps).C ps := hR ps p ps le_rfl hp |>.symm
  refine prop3_depolarizing_run P (R p) M hS0 hw0 hf0 hf1 hn hq h1 hp ?_ ?_ hN2 hp1
  · rw [hC]; exact hE
  · rw [hC]; exact hN

/-- **Proposition 3 (modified channel), existence form.** As `prop3_exists` for the
trace-decreasing channel, with no upper bound on `N`. -/
theorem prop3_modified_exists {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) (hR : Trajectory P R) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (hlt : Ecirc P ψ0 ((R 0).C 0) < P.E1)
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    ∃ pstar Ns : ℕ, 1 ≤ pstar ∧
      Ecirc P ψ0 ((R pstar).C pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width) ∧
      Ns = Nstar P (betaStar f pstar S0 ((R pstar).C pstar ψ0)) ∧
      ∀ (p N : ℕ) (hp : pstar ≤ p) (hpos : 1 ≤ p), p1 f N ≤ p → Ns ≤ N →
        ∀ (M : ShotModel Z ↥(Finset.Icc 1 p)),
          (∀ (j : ↥(Finset.Icc 1 p)) z, q M j z = f ^ (j : ℕ) * ‖(R p).C j ψ0 z‖ ^ 2) →
          expect M (fun _ => N) (fun ω => ES P.H (retained S0 ω))
            < expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩⟩)
                (fun _ : Unit => p * N) (fun ω => ES P.H (retained S0 ω)) := by
  obtain ⟨ps, h1, hE⟩ := choose_pstar P R hR hκ hlt hw0
  refine ⟨ps, _, h1, hE, rfl, ?_⟩
  intro p N hp hpos hp1 hN M hq
  have hC : (R p).C ps = (R ps).C ps := hR ps p ps le_rfl hp |>.symm
  refine prop3_modified_run P (R p) M hS0 hw0 hf0 hf1 hq h1 hp ?_ ?_ hp1
  · rw [hC]; exact hE
  · rw [hC]; exact hN

end DepolarizingProp
end ASQCI
