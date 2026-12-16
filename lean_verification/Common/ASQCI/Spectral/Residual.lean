import ASQCI.Core.Setting

/-!
# Residual inequality

For a unit vector `ψ` with energy `E = ⟨ψ,Hψ⟩`, `‖(H - E)ψ‖² ≥ (E - E0)(E1 - E)`
(`residual_bound`).  Used in the convergence analysis of ADAPT (`ASQCI.Adapt.Lemma1`).
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace ASQCI
namespace Setting
variable {Z : Type*} [Fintype Z] [DecidableEq Z] (P : Setting Z)

/-- Residual inequality: for a unit vector `ψ` with `E = ⟨ψ,Hψ⟩`,
`‖(H - E)ψ‖² ≥ (E - E0)(E1 - E)`. -/
theorem residual_bound [Nontrivial Z] (ψ : EuclideanSpace ℂ Z) (hψ : ‖ψ‖ = 1) :
    (qf P.H ψ - P.E0) * (P.E1 - qf P.H ψ)
      ≤ ‖Matrix.toEuclideanLin P.H ψ - (qf P.H ψ : ℂ) • ψ‖ ^ 2 := by
  set E := qf P.H ψ with hE
  have hsym : (Matrix.toEuclideanLin P.H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr P.herm
  have hc : ∀ i, inner ℂ (P.b i) (Matrix.toEuclideanLin P.H ψ - (E : ℂ) • ψ)
      = ((P.lam i : ℂ) - E) * inner ℂ (P.b i) ψ := by
    intro i
    rw [inner_sub_right, inner_smul_right, ← hsym (P.b i) ψ, P.toEuclideanLin_b i,
      inner_smul_left]
    simp; ring
  have hN : ‖Matrix.toEuclideanLin P.H ψ - (E : ℂ) • ψ‖ ^ 2
      = ∑ i, (P.lam i - E) ^ 2 * ‖inner ℂ (P.b i) ψ‖ ^ 2 := by
    rw [← sum_sq_inner P.b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, norm_mul]
    have : ‖((P.lam i : ℂ) - E)‖ = |P.lam i - E| := by
      rw [← Complex.ofReal_sub]; exact Complex.norm_real _
    rw [this, mul_pow, sq_abs]
  have h1 : ∑ i, ‖inner ℂ (P.b i) ψ‖ ^ 2 = 1 := by rw [sum_sq_inner, hψ]; norm_num
  have h2 : ∑ i, P.lam i * ‖inner ℂ (P.b i) ψ‖ ^ 2 = E := (P.qf_H ψ).symm
  have hHH : qf P.HH ψ = ∑ i, ((P.lam i - P.E0) * (P.lam i - P.E1)) * ‖inner ℂ (P.b i) ψ‖ ^ 2 :=
    qf_eq_expand P.HH_herm P.b _ P.HH_b ψ
  have hnn := P.prod_nonneg ψ
  rw [hHH] at hnn
  rw [hN]
  have key : ∑ i, (P.lam i - E) ^ 2 * ‖inner ℂ (P.b i) ψ‖ ^ 2 - (E - P.E0) * (P.E1 - E)
      = ∑ i, ((P.lam i - P.E0) * (P.lam i - P.E1)) * ‖inner ℂ (P.b i) ψ‖ ^ 2 := by
    have hlin : ∑ i, (P.lam i - E) * ‖inner ℂ (P.b i) ψ‖ ^ 2 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, h2, ← Finset.mul_sum, h1]; ring
    have : (E - P.E0) * (P.E1 - E) = ∑ i, ((E - P.E0) * (P.E1 - E)) * ‖inner ℂ (P.b i) ψ‖ ^ 2 := by
      rw [← Finset.mul_sum, h1]; ring
    rw [this, ← Finset.sum_sub_distrib]
    have e : ∀ i, (P.lam i - E) ^ 2 * ‖inner ℂ (P.b i) ψ‖ ^ 2
        - ((E - P.E0) * (P.E1 - E)) * ‖inner ℂ (P.b i) ψ‖ ^ 2
        = ((P.lam i - P.E0) * (P.lam i - P.E1)) * ‖inner ℂ (P.b i) ψ‖ ^ 2
          + (P.E0 + P.E1 - 2 * E) * ((P.lam i - E) * ‖inner ℂ (P.b i) ψ‖ ^ 2) := by
      intro i; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hlin]; ring
  linarith

end Setting
end ASQCI
