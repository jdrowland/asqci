import ASQCI.Core.Setting

open scoped InnerProductSpace ComplexOrder

/-!
# Fidelity bound

For a unit vector `ψ` with energy `E(ψ)`, a phase `θ` aligns `ψ` with the ground state `g` and
`‖θψ - g‖² ≤ 2(E(ψ) - E0)/Δ` (`Setting.fidelity_bound`); used in the proof of Theorem 1.
-/

namespace ASQCI
namespace Setting
variable {Z : Type*} [Fintype Z] [DecidableEq Z] (P : Setting Z)

/-- Fidelity bound after phase alignment: for a unit vector `ψ` there is a unit phase `θ` with
`⟨g, θψ⟩` real and nonnegative and `‖θψ - g‖² ≤ 2 (E(ψ) - E0)/Δ`, `E(ψ) = ⟨ψ,Hψ⟩`. -/
theorem fidelity_bound [Nontrivial Z] (ψ : EuclideanSpace ℂ Z) (hψ : ‖ψ‖ = 1) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ inner ℂ P.g (θ • ψ) = ((‖inner ℂ P.g ψ‖ : ℝ) : ℂ) ∧
      ‖θ • ψ - P.g‖ ^ 2 ≤ 2 * (qf P.H ψ - P.E0) / P.gap := by
  set a := inner ℂ P.g ψ with ha
  have hle : ‖a‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) P.g ψ
    rwa [P.norm_g, hψ, one_mul] at this
  obtain ⟨θ, hθ, hθa⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ * a = ((‖a‖ : ℝ) : ℂ) := by
    by_cases h0 : a = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨(starRingEnd ℂ) a / (‖a‖ : ℂ), ?_, ?_⟩
      · have : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        rw [norm_div]; simp [this]
      · have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        rw [div_mul_eq_mul_div, div_eq_iff hn, Complex.conj_mul']; ring
  have hin : inner ℂ P.g (θ • ψ) = ((‖a‖ : ℝ) : ℂ) := by
    rw [inner_smul_right, hθa]
  refine ⟨θ, hθ, hin, ?_⟩
  have hn1 : ‖θ • ψ‖ = 1 := by rw [norm_smul, hθ, hψ, one_mul]
  have hre : RCLike.re (inner ℂ (θ • ψ) P.g) = ‖a‖ := by
    rw [← inner_conj_symm, hin]; simp
  have hsq : ‖θ • ψ - P.g‖ ^ 2 = 2 - 2 * ‖a‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, hn1, P.norm_g]; ring
  have hgb := P.gap_bound ψ
  rw [hψ] at hgb
  have hΔ := P.gap_pos
  rw [hsq, le_div_iff₀ hΔ]
  have h0 : 0 ≤ ‖a‖ := norm_nonneg _
  have h1 : ‖inner ℂ P.g ψ‖ = ‖a‖ := rfl
  rw [h1] at hgb
  have : 2 - 2 * ‖a‖ ≤ 2 * (1 - ‖a‖ ^ 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hΔ.le]

end Setting
end ASQCI
