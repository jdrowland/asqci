import Mathlib

/-!
# Scalar recursion behind Lemma 1

A real-sequence lemma: a recursion `e_{j+1} ≤ e_j - (κ/Λ) e_j (E1 - E0 - e_j)` yields geometric decay of
`e_j = E_j - E0` (`recursion_bound`).  Applied in `ASQCI.Adapt.Lemma1`.
-/

namespace ASQCI
namespace Lemma1Recursion

/-- Core recursion of Lemma 1. `E j` = circuit energy after step j, `E 0 = Einit`.
Hypotheses: `E0 ≤ E j` (variational), `Einit < E1`, `0 < κ ≤ 1`, `E1 - E0 ≤ Λ`, and
`E (j+1) - E0 ≤ e_j - (κ/Λ) e_j (E1 - E0 - e_j)`. Conclusion: geometric decay with
`γ = 1 - κ (E1 - Einit)/Λ ∈ [0,1)`. Monotonicity `E j ≤ Einit` is derived, not assumed. -/
theorem recursion_bound (E : ℕ → ℝ) (E0 E1 Einit Λ κ : ℝ)
    (h0 : E 0 = Einit) (hge : ∀ j, E0 ≤ E j) (hlt : Einit < E1)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hΛ : E1 - E0 ≤ Λ)
    (hrec : ∀ j, E (j+1) - E0 ≤ (E j - E0) - κ / Λ * (E j - E0) * (E1 - E0 - (E j - E0))) :
    (0 ≤ 1 - κ * (E1 - Einit) / Λ ∧ 1 - κ * (E1 - Einit) / Λ < 1) ∧
    ∀ j, 0 ≤ E j - E0 ∧
      E j - E0 ≤ (Einit - E0) * (1 - κ * (E1 - Einit) / Λ) ^ j := by
  have hE0i : E0 ≤ Einit := h0 ▸ hge 0
  have hΛpos : 0 < Λ := by linarith
  have hδ : 0 < E1 - Einit := by linarith
  have hfrac_pos : 0 < κ * (E1 - Einit) / Λ := by positivity
  have hfrac_le : κ * (E1 - Einit) / Λ ≤ 1 := by
    rw [div_le_one hΛpos]
    nlinarith
  have hγ : 0 ≤ 1 - κ * (E1 - Einit) / Λ := by linarith
  refine ⟨⟨hγ, by linarith⟩, ?_⟩
  intro j
  induction j with
  | zero => simp [h0]; linarith
  | succ n ih =>
    obtain ⟨hn0, hn⟩ := ih
    set γ := 1 - κ * (E1 - Einit) / Λ with hγdef
    have hγn : γ ^ n ≤ 1 := pow_le_one₀ hγ (by linarith)
    have hEn : E n ≤ Einit := by
      have : (Einit - E0) * γ ^ n ≤ Einit - E0 := by
        have := mul_le_mul_of_nonneg_left hγn (sub_nonneg.2 hE0i); linarith
      linarith
    have hstep : E (n+1) - E0 ≤ (E n - E0) * γ := by
      have h1 := hrec n
      have h2 : κ / Λ * (E1 - Einit) ≤ κ / Λ * (E1 - E0 - (E n - E0)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      have h3 : κ / Λ * (E n - E0) * (E1 - Einit) ≤ κ / Λ * (E n - E0) * (E1 - E0 - (E n - E0)) := by
        have := mul_le_mul_of_nonneg_left h2 hn0
        nlinarith
      have h4 : κ * (E1 - Einit) / Λ = κ / Λ * (E1 - Einit) := by ring
      rw [hγdef, h4]; nlinarith
    refine ⟨by linarith [hge (n+1)], ?_⟩
    calc E (n+1) - E0 ≤ (E n - E0) * γ := hstep
      _ ≤ (Einit - E0) * γ ^ n * γ := mul_le_mul_of_nonneg_right hn hγ
      _ = (Einit - E0) * γ ^ (n+1) := by ring

end Lemma1Recursion
end ASQCI
