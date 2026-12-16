import Mathlib
import ASQCI.Core.Setting
import ASQCI.Spectral.Residual
import ASQCI.Adapt.Algorithm
import ASQCI.Adapt.Lemma1Recursion

/-!
# Lemma 1: geometric convergence of ADAPT

Proves `lemma1` (lemma:adapt-circuit-convergence): under the pool condition with constant `κ` and
`E_init < E1`, the circuit energies of a `Run` satisfy `0 ≤ E_j - E0 ≤ (E_init - E0) γ^j` with
`γ = 1 - κ (E1 - E_init)/Λ`.  The per-step inequality comes from `Adapt.Run.decrease_residual` and
`Spectral.Residual`; the scalar recursion is `ASQCI.Lemma1Recursion.recursion_bound`.
-/

open scoped InnerProductSpace ComplexOrder
namespace ASQCI
namespace Adapt
namespace Run
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
  {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ}
  {ψ0 : EuclideanSpace ℂ Z} {p : ℕ} (R : Run P pool Λ ψ0 p)

/-- **Lemma 1** (lemma:adapt-circuit-convergence). If `E_init = E(C_0) < E_1` (`E(C_0) = ⟨ψ0|H|ψ0⟩`
when `C_0 = 1`) and the pool condition holds with constant `κ` (which includes `0 < κ ≤ 1`), then
`γ = 1 - κ (E_1 - E_init)/Λ ∈ [0,1)` and `0 ≤ E_j - E_0 ≤ (E_init - E_0) γ^j` for all `j ≤ p`. -/
theorem lemma1 {κ : ℝ} (hκ : R.PoolCondition κ)
    (hlt : Ecirc P ψ0 (R.C 0) < P.E1) :
    (0 ≤ 1 - κ * (P.E1 - Ecirc P ψ0 (R.C 0)) / Λ ∧ 1 - κ * (P.E1 - Ecirc P ψ0 (R.C 0)) / Λ < 1) ∧
    ∀ j, j ≤ p → 0 ≤ Ecirc P ψ0 (R.C j) - P.E0 ∧
      Ecirc P ψ0 (R.C j) - P.E0 ≤
        (Ecirc P ψ0 (R.C 0) - P.E0) * (1 - κ * (P.E1 - Ecirc P ψ0 (R.C 0)) / Λ) ^ j := by
  have hΛ := R.Λ_pos
  have hκ' := hκ
  obtain ⟨hκ0, hκ1, -⟩ := hκ'
  set E : ℕ → ℝ := fun j => Ecirc P ψ0 (R.C (min j p)) with hE
  have hΛW : P.E1 - P.E0 ≤ Λ := by
    have := P.E1_le_Emax
    have := R.Λ_ge
    unfold Setting.width at this
    linarith
  have hge : ∀ j, P.E0 ≤ E j := fun j => R.E0_le_energy (min_le_right j p)
  have hres : ∀ j, j < p → E (j + 1) - P.E0 ≤ (E j - P.E0) - κ / Λ * (E j - P.E0) * (P.E1 - P.E0 - (E j - P.E0)) := by
    intro j hj
    have h1 := (R.decrease_residual hκ hj)
    have hu := R.state_unit hj.le
    have hH : Hop P (R.C j ψ0) = Matrix.toEuclideanLin P.H (R.C j ψ0) := Hop_apply P _
    have hr : (Ecirc P ψ0 (R.C j) - P.E0) * (P.E1 - Ecirc P ψ0 (R.C j)) ≤
        ‖Hop P (R.C j ψ0) - (Ecirc P ψ0 (R.C j) : ℂ) • R.C j ψ0‖ ^ 2 := by
      rw [hH]; exact P.residual_bound (R.C j ψ0) hu
    have hk : 0 ≤ κ / Λ := by positivity
    have h2 := mul_le_mul_of_nonneg_left hr hk
    have e1 : E (j + 1) = Ecirc P ψ0 (R.C (j + 1)) := by
      show Ecirc P ψ0 (R.C (min (j+1) p)) = _; rw [min_eq_left (by omega)]
    have e2 : E j = Ecirc P ψ0 (R.C j) := by
      show Ecirc P ψ0 (R.C (min j p)) = _; rw [min_eq_left (by omega)]
    rw [e1, e2]
    nlinarith [h1.1, h1.2, h2]
  have hmono : ∀ j, E j ≤ Ecirc P ψ0 (R.C 0) := fun j => R.energy_antitone (Nat.zero_le _) (min_le_right j p)
  have h0 : E 0 = Ecirc P ψ0 (R.C 0) := by simp [hE]
  set Einit := Ecirc P ψ0 (R.C 0) with hEi
  set E0 := P.E0 with hE0d
  set E1 := P.E1 with hE1d
  have hE0i : E0 ≤ Einit := h0 ▸ hge 0
  have hΛpos : 0 < Λ := hΛ
  have hδ : 0 < E1 - Einit := by linarith
  have hfrac_pos : 0 < κ * (E1 - Einit) / Λ := by positivity
  have hfrac_le : κ * (E1 - Einit) / Λ ≤ 1 := by
    rw [div_le_one hΛpos]; nlinarith
  have hγ : 0 ≤ 1 - κ * (E1 - Einit) / Λ := by linarith
  refine ⟨⟨hγ, by linarith⟩, ?_⟩
  intro j
  induction j with
  | zero => intro _; simp [hEi]; linarith
  | succ n ih =>
    intro hnp
    obtain ⟨hn0, hn⟩ := ih (by omega)
    set γ := 1 - κ * (E1 - Einit) / Λ with hγdef
    have hEn : E n ≤ Einit := hmono n
    have eE : ∀ m, m ≤ p → E m = Ecirc P ψ0 (R.C m) := fun m hm => by
      show Ecirc P ψ0 (R.C (min m p)) = _; rw [min_eq_left hm]
    have hstep : Ecirc P ψ0 (R.C (n+1)) - E0 ≤ (Ecirc P ψ0 (R.C n) - E0) * γ := by
      have h1 := hres n (by omega)
      rw [eE _ hnp, eE n (by omega)] at h1
      have h2 : κ / Λ * (E1 - Einit) ≤ κ / Λ * (E1 - E0 - (Ecirc P ψ0 (R.C n) - E0)) := by
        have := hmono n; rw [eE n (by omega)] at this
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      have h3 : κ / Λ * (Ecirc P ψ0 (R.C n) - E0) * (E1 - Einit) ≤ κ / Λ * (Ecirc P ψ0 (R.C n) - E0) * (E1 - E0 - (Ecirc P ψ0 (R.C n) - E0)) := by
        have := mul_le_mul_of_nonneg_left h2 hn0
        nlinarith
      have h4 : κ * (E1 - Einit) / Λ = κ / Λ * (E1 - Einit) := by ring
      rw [hγdef, h4]; nlinarith
    refine ⟨by linarith [R.E0_le_energy hnp], ?_⟩
    calc Ecirc P ψ0 (R.C (n+1)) - E0 ≤ (Ecirc P ψ0 (R.C n) - E0) * γ := hstep
      _ ≤ (Einit - E0) * γ ^ n * γ := mul_le_mul_of_nonneg_right hn hγ
      _ = (Einit - E0) * γ ^ (n+1) := by ring

omit [Nontrivial Z] in
/-- with `C_0 = 1` the initial energy is the paper's `E_init = ⟨ψ0|H|ψ0⟩`. -/
theorem Ecirc_one (ψ0 : EuclideanSpace ℂ Z) : Ecirc P ψ0 (1 : Op Z) = qf P.H ψ0 := rfl

end Run
end Adapt
end ASQCI
