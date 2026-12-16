import ASQCI.H2C.Model

/-!
# Algorithm 2 under `GlobalOpt`: the safeguard never fires

If every optimization in a run of the ADAPT procedure (`Run`, Algorithm `alg:adapt`) returns a global
minimizer over all appended angles (`GlobalOpt R`) and `C_0 = 1`, then the fallback circuit
`e^{-g A/(2Λ)} C_j` is never preferred over the optimized circuit.  `fallback_energy` bounds the fallback
energy by `E_j - g²/(4Λ)` (via `taylor_energy`); the global minimum is at most that, so the optimizer's
output is always accepted.

Main theorem `safeguard_never_fires`: for such a run, every `C_j` (`j ≤ p`) equals `ansatz R.A j θ` for some
angle vector `θ`, and whenever the gradient `grad P (A (j+1)) (C_j ψ_0)` is nonzero, `C_{j+1} = R.Copt (j+1)`.
Paper: the safeguard remark in Appendix `sec:proof-h2-pooling-advantage` (an exact global optimum does at
least as well as the fallback).
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace GlobalOptSafeguard

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z] {P : Setting Z}
  {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}

omit [Nontrivial Z] in
private lemma ansatz_snoc (A : ℕ → Op Z) (j : ℕ) (θ : Fin j → ℝ) (c : ℝ) :
    ansatz A (j + 1) (Fin.snoc θ c) = ev (A (j + 1)) c * ansatz A j θ := by
  simp [ansatz, Fin.snoc_last, Fin.snoc_castSucc]

/-- the fallback circuit `e^{-g A/(2Λ)} C_j` has energy `≤ E_j - g²/(4Λ)` -/
private lemma fallback_energy (R : Run P pool Λ ψ0 p) {j : ℕ} (hj : j < p) :
    Ecirc P ψ0 (ev (R.A (j + 1)) (-(grad P (R.A (j + 1)) (R.C j ψ0)) / (2 * Λ)) * R.C j)
      ≤ Ecirc P ψ0 (R.C j) - (grad P (R.A (j + 1)) (R.C j ψ0)) ^ 2 / (4 * Λ) := by
  have hΛpos := R.Λ_pos
  have hCψ : ‖R.C j ψ0‖ = 1 := R.state_unit hj.le
  have := taylor_energy P (R.pool_antiherm _ (R.A_mem j hj)) (R.pool_norm _ (R.A_mem j hj))
    hCψ R.Λ_ge (-(grad P (R.A (j + 1)) (R.C j ψ0)) / (2 * Λ))
  unfold Ecirc
  have e : (ev (R.A (j + 1)) (-(grad P (R.A (j + 1)) (R.C j ψ0)) / (2 * Λ)) * R.C j) ψ0 =
      ev (R.A (j + 1)) (-(grad P (R.A (j + 1)) (R.C j ψ0)) / (2 * Λ)) (R.C j ψ0) := rfl
  rw [e]
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Algorithm 2 under `GlobalOpt`: the safeguard never fires, and every `C_j` is an ansatz point.** -/
theorem safeguard_never_fires (R : Run P pool Λ ψ0 p) (h0 : R.C 0 = 1) (hG : GlobalOpt R) :
    (∀ j, j ≤ p → ∃ θ : Fin j → ℝ, R.C j = ansatz R.A j θ) ∧
    (∀ j, j < p → grad P (R.A (j + 1)) (R.C j ψ0) ≠ 0 → R.C (j + 1) = R.Copt (j + 1)) := by
  have key : ∀ j, j < p → (∃ θ : Fin j → ℝ, R.C j = ansatz R.A j θ) →
      grad P (R.A (j + 1)) (R.C j ψ0) ≠ 0 → R.C (j + 1) = R.Copt (j + 1) := by
    intro j hj ⟨θ, hθ⟩ hg
    obtain ⟨θo, hCo, hmin⟩ := hG j hj
    rw [R.C_succ j hj]
    unfold step
    rw [ite_eq_left hg, ite_eq_right]
    rw [not_lt]
    have h1 := hmin (Fin.snoc θ (-(grad P (R.A (j + 1)) (R.C j ψ0)) / (2 * Λ)))
    rw [ansatz_snoc, ← hθ, ← hCo] at h1
    exact h1.trans (fallback_energy R hj)
  have first : ∀ j, j ≤ p → ∃ θ : Fin j → ℝ, R.C j = ansatz R.A j θ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Fin.elim0, by simp [ansatz, h0]⟩
    | succ n ih =>
      intro hn
      have hn' : n < p := by omega
      obtain ⟨θ, hθ⟩ := ih hn'.le
      by_cases hg : grad P (R.A (n + 1)) (R.C n ψ0) ≠ 0
      · rw [key n hn' ⟨θ, hθ⟩ hg]
        obtain ⟨θo, hCo, -⟩ := hG n hn'
        exact ⟨θo, hCo⟩
      · refine ⟨Fin.snoc θ 0, ?_⟩
        rw [ansatz_snoc, ev_zero, one_mul, ← hθ, R.C_succ n hn']
        unfold step
        rw [ite_eq_right hg]
  exact ⟨first, fun j hj hg => key j hj (first j hj.le) hg⟩

end GlobalOptSafeguard
end H2C
end ASQCI
