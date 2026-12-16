import Mathlib
import ASQCI.Convergence.Corollary1
import ASQCI.Convergence.Theorem1AlmostSure

open scoped InnerProductSpace ComplexOrder
open Finset Filter

/-!
# Corollary 1, almost-sure part

Almost-sure convergence `E_p^ASQD → E0` on the infinite-run probability space of
`Theorem1Ae.almost_sure_convergence`, obtained from the Rayleigh-Ritz sandwich of `Corollary1.sandwich`.
-/

namespace ASQCI
namespace Corollary1Final
open Shots Theorem1Ae

open Adapt in
/-- **Corollary 1, almost-sure part.**  On the infinite-run probability space of
`Theorem1Ae.almost_sure_convergence` (`runMeasure M N`), let `D p ω` be any ASQD diagonalization
space with `retained S0 (restrictRun p ω) ⊆ D p ω` (it contains every configuration ASQCI retains
from the same raw samples).  Then `E_p^ASQD → E0` almost surely. -/
theorem asqd_almost_sure_convergence
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ShotModel Z ℕ) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q M i.val z)
    (D : ∀ _p : ℕ, (ℕ → Fin N → Option Z) → Finset Z)
    (hD : ∀ p ω, retained S0 (restrictRun p ω) ⊆ D p ω) :
    ∀ᵐ ω ∂(runMeasure M N),
      Tendsto (fun p : ℕ => ES P.H (D p ω)) atTop (nhds P.E0) := by
  have : Nonempty Z := ⟨hS0.choose⟩
  refine Corollary1.asqd_ae_tendsto (runMeasure M N) P.E0
    (fun p ω => ES P.H (D p ω)) (fun p ω => ES P.H (retained S0 (restrictRun p ω))) ?_
    (almost_sure_convergence R hκ Einit hEinit hlt M N hN S0 hS0 F Fmin hFmin hF hq)
  intro p ω
  have := Corollary1.sandwich P S0 hS0 (restrictRun p ω) (D p ω) (hD p ω)
  constructor <;> linarith [this.1, this.2]

end Corollary1Final
end ASQCI
