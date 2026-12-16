import Mathlib
import ASQCI.H2.PairBlock
import ASQCI.H2.Selection

/-!
# H2 chain: single-site optimality (Appendix C.2)

Derives the angle estimates `sin²(θ-θ_g) ≤ ε/Ω` and `|sin 2(θ-θ_g)| ≤ ε/Ω` for each reoptimized
angle from its global optimality (comparison with the reference minimizer, and stationarity), and
feeds them into the finite-coupling pooling threshold.
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel

namespace ASQCI
namespace H2Opt

/-- Single-site optimality estimates (paper C.2: "comparison with the reference minimizer in the same
product ansatz" and "stationarity").  The reoptimized angle `θ` of one molecule minimizes
`t ↦ energy t + w t`, where `w t` is the (bounded, `|w| ≤ ε`) contribution of the rest of the
state and the coupling `V` (`‖V‖ ≤ ε`) as a function of this angle, with gradient `|w'| ≤ 2ε`
(`grad_pert`).  Then `sin²(θ-θ_g) ≤ ε/Ω` and `|sin 2(θ-θ_g)| ≤ ε/Ω`. -/
theorem site_angle_estimates {EB EA J ε θ : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA)
    (w : ℝ → ℝ) (hw : ∀ t, |w t| ≤ ε) (hmin : ∀ t, energy EB EA J θ + w θ ≤ energy EB EA J t + w t)
    (w' : ℝ) (hw' : HasDerivAt w w' θ) (hw'b : |w'| ≤ 2 * ε) :
    sin (θ - thg EB EA J) ^ 2 ≤ ε / Om EB EA J ∧ |sin (2 * (θ - thg EB EA J))| ≤ ε / Om EB EA J := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have e1 := energy_above_ground hJ hd θ
  have e2 := energy_above_ground hJ hd (thg EB EA J)
  simp only [sub_self, sin_zero] at e2
  have h1 := hmin (thg EB EA J)
  have a1 := abs_le.mp (hw θ)
  have a2 := abs_le.mp (hw (thg EB EA J))
  constructor
  · rw [le_div_iff₀ hO]
    nlinarith
  · have hg : HasDerivAt (fun t => energy EB EA J t + w t)
        (2 * Om EB EA J * sin (2 * (θ - thg EB EA J)) + w') θ :=
      (energy_deriv hJ hd θ).add hw'
    have hloc : IsLocalMin (fun t => energy EB EA J t + w t) θ :=
      Filter.Eventually.of_forall hmin
    have h0 := hloc.hasDerivAt_eq_zero hg
    have : sin (2 * (θ - thg EB EA J)) = -w' / (2 * Om EB EA J) := by
      field_simp; linarith
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Om EB EA J), div_le_div_iff₀ (by positivity) hO]
    nlinarith [abs_nonneg w']


/-- Finite-coupling pooling advantage with the angle estimates derived from single-site optimality
of each reoptimized angle (and radius `ρ = Δ_loc/2` fixed).  Remaining explicit hypotheses are the
ADAPT-trajectory structure (circuit shapes `hfp,hfs*`), the product configuration model of `g⁰`
(`zc`, `hsupp`, `hmu`), `Δ_loc ≤ Δ₀`, `W₀ ≤ m w_loc` (see `H2Traj.reference_spectrum`). -/
theorem pooling_threshold_optimal {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < Dl / 2 ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, ∃ (v : ℝ → ℝ) (v' : ℝ), (∀ t, |v t| ≤ ε) ∧
            (∀ t, energy EB EA J (θ j r) + v (θ j r) ≤ energy EB EA J t + v t) ∧
            HasDerivAt v v' (θ j r) ∧ |v'| ≤ 2 * ε) →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        (∀ x, fp (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (N0f (qq EB EA J) s Dl w m) *
          (1 - circProb m 1 (fun r => sin (θ 1 r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (fun r => sin (θ j r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        P.width * omitW fp P.g /
          (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ :=
    pooling_threshold_angles hJ hd hm hs hs1 hDl hw (half_pos hDl) le_rfl hV hVn
  refine ⟨εs, h0, h1, h2, h3, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc hgap hW zc hinj hsupp hmu θ hopt
  refine hmain ε he0 he1 P P0 hc hgap hW zc hinj hsupp hmu θ ?_ ?_
  · intro j r
    obtain ⟨v, v', hv, hmin, hd', hb⟩ := hopt j r
    exact (site_angle_estimates hJ hd v hv hmin v' hd' hb).1
  · intro j r
    obtain ⟨v, v', hv, hmin, hd', hb⟩ := hopt j r
    exact (site_angle_estimates hJ hd v hv hmin v' hd' hb).2
end H2Opt
end ASQCI
