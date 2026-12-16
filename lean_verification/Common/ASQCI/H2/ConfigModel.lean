import Mathlib
import ASQCI.H2.FinalShrink

/-!
# H2 chain: product form of the reference ground state (Appendix C.2)

The squared amplitudes of the product state `⊗_r η(θ_g)` on the paired configurations are the
product weights `mu q`.
-/

open Real ASQCI.H2Pair ASQCI.H2Adv ASQCI.H2Group

namespace ASQCI
namespace H2Config

/-- Product form of the decoupled ground state in the paired-configuration basis:
amplitude of configuration x (x r = true : antibonding-squared A^2 on molecule r) is
`prod_r eta(theta_g)_{x r}` with eta(theta) = (cos theta, -sin theta). -/
lemma norm_sq_prod {EB EA J : ℝ} {m : ℕ} {Z : Type} (g : Z → ℂ) (zc : (Fin m → Bool) → Z)
    (h : ∀ x, g (zc x) = ∏ r : Fin m, (((eta (thg EB EA J)) (if x r then 1 else 0) : ℝ) : ℂ)) :
    ∀ x, ‖g (zc x)‖ ^ 2 = mu (qq EB EA J) x := by
  intro x
  rw [h x, norm_prod, ← Finset.prod_pow, mu]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases hx : x r
  · simp [hx, eta, qq]
  · simp [hx, eta, qq, Real.cos_sq']

end H2Config
end ASQCI
