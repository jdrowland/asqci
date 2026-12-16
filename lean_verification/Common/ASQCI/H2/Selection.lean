import Mathlib
import ASQCI.H2.PairBlock
import ASQCI.H2.Perturbation
import ASQCI.H2.Allocation
import ASQCI.H2.PoolingThreshold
import ASQCI.H2.GroupBounds

/-!
# H2 chain: corrected-probability interval (Appendix C.2)

From the angle estimates for a reoptimized angle, the antibonding probability lies in
`[q_-, q_+]` with `0 < q_- ≤ q_+ < 1/2` (eqn:h2-corrected-probability-interval); a version of
`pooling_threshold_model` with the corrected angles as the only hypothesis on the circuits.
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group

namespace ASQCI
namespace H2Sel

/-- Angle window: `0 ≤ θ_g - dθ` and `θ_g + dθ ≤ π/4` for `0 ≤ ε < J`, `ε < δ/2`. -/
lemma dth_window {EB EA J ε : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) (he : 0 ≤ ε)
    (hεJ : ε < J) (_hεd : ε < dl EB EA / 2) :
    0 ≤ thg EB EA J - dth EB EA J ε ∧ thg EB EA J + dth EB EA J ε ≤ Real.pi / 2 := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hpi := Real.pi_pos
  have hs2 := sin_two_thg hJ hd
  have hc2 := cos_two_thg hJ hd
  have hg0 : 0 < thg EB EA J := by
    unfold thg; have := Real.arctan_pos.mpr (div_pos hJ hd); linarith
  have hg1 := thg_lt hJ hd
  have hεO : ε / Om EB EA J < J / Om EB EA J := div_lt_div_of_pos_right hεJ hO
  have hJle : J / Om EB EA J ≤ 1 := by
    rw [div_le_one hO]
    have := Om_sq (EB := EB) (EA := EA) (J := J)
    nlinarith [Real.sqrt_nonneg (dl EB EA ^ 2 + J ^ 2)]
  have e1 : arcsin (J / Om EB EA J) = 2 * thg EB EA J := by
    rw [← hs2]; exact Real.arcsin_sin (by linarith) (by linarith)
  have hε0 : 0 ≤ ε / Om EB EA J := by positivity
  have a1 : arcsin (ε / Om EB EA J) < 2 * thg EB EA J := by
    rw [← e1]; exact Real.arcsin_lt_arcsin (by linarith) hεO hJle
  have a0 : 0 ≤ arcsin (ε / Om EB EA J) := Real.arcsin_nonneg.mpr hε0
  have hdt : dth EB EA J ε = arcsin (ε / Om EB EA J) / 2 := rfl
  constructor <;> linarith

/-- `sin²` of an angle within `dθ` of `θ_g` (modulo `π`) lies in `[q_-, q_+]`. -/
theorem sin_sq_mem {EB EA J ε θ : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) (he : 0 ≤ ε)
    (hεJ : ε < J) (hεd : ε < dl EB EA / 2)
    (hθ : ∃ k : ℤ, |θ - thg EB EA J - k * Real.pi| ≤ dth EB EA J ε) :
    qm EB EA J ε ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ qp EB EA J ε := by
  obtain ⟨k, hk⟩ := hθ
  obtain ⟨w0, w1⟩ := dth_window hJ hd he hεJ hεd
  have hpi := Real.pi_pos
  set g := thg EB EA J
  set D := dth EB EA J ε
  set y := θ - g - k * Real.pi with hy
  have hyb := abs_le.mp hk
  have key : ∀ z, sin z ^ 2 = (1 - cos (2 * z)) / 2 := fun z => by
    rw [Real.sin_sq_eq_half_sub]; ring
  have hper : sin θ ^ 2 = sin (g + y) ^ 2 := by
    rw [key, key]
    have := Real.cos_periodic.sub_int_mul_eq (x := 2 * θ) k
    rw [show 2 * (g + y) = 2 * θ - k * (2 * π) by rw [hy]; ring, this]
  rw [hper]
  unfold qm qp
  simp only [key]
  have hlo : cos (2 * (g + D)) ≤ cos (2 * (g + y)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hhi : cos (2 * (g + y)) ≤ cos (2 * (g - D)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

/-- Corrected-probability interval (paper Eq. h2-corrected-probability-interval): if the reoptimized
angle `θ` satisfies the energy/stationarity estimates `sin²(θ-θ_g) ≤ ε/Ω` and `|sin 2(θ-θ_g)| ≤ ε/Ω`
(`ε < Ω/2` is implied by `ε < δ/2 ≤ Ω/2`), then the antibonding probability `sin² θ ∈ [q_-, q_+]`
with `0 < q_- ≤ q_+ < 1/2`. -/
theorem corrected_prob_mem {EB EA J ε θ : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) (he : 0 ≤ ε)
    (hεJ : ε < J) (hεd : ε < dl EB EA / 2)
    (h1 : sin (θ - thg EB EA J) ^ 2 ≤ ε / Om EB EA J)
    (h2 : |sin (2 * (θ - thg EB EA J))| ≤ ε / Om EB EA J) :
    (0 < qm EB EA J ε ∧ qm EB EA J ε ≤ qp EB EA J ε ∧ qp EB EA J ε < 1 / 2) ∧
    qm EB EA J ε ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ qp EB EA J ε := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hdO : dl EB EA ≤ Om EB EA J := by
    unfold Om; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hεO : ε < Om EB EA J / 2 := by linarith
  obtain ⟨k, hk⟩ := angle_bound hO he hεO h1 h2
  refine ⟨q_interval hJ hd he hεJ hεd, sin_sq_mem hJ hd he hεJ hεd ⟨k, ?_⟩⟩
  unfold dth; exact hk

/-- `pooling_threshold_model` with hypothesis (e) discharged: the corrected angles `θ j r` are only
assumed to satisfy the energy/stationarity estimates `sin²(θ-θ_g) ≤ ε/Ω`, `|sin 2(θ-θ_g)| ≤ ε/Ω`
(for the coupling size `ε = ‖H-H⁰‖` at hand); the probabilities are `p j r = sin² θ j r`. -/
theorem pooling_threshold_angles {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ Dl / 2) {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, sin (θ j r - thg EB EA J) ^ 2 ≤ ε / Om EB EA J) →
          (∀ j r, |sin (2 * (θ j r - thg EB EA J))| ≤ ε / Om EB EA J) →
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
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ := pooling_threshold_model hJ hd hm hs hs1 hDl hw hρ hρD hV hVn
  refine ⟨εs, h0, h1, h2, h3, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc hgap hW zc hinj hsupp hmu θ ha hb fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
  have hεJ : ε < J := lt_of_le_of_lt he1 h2
  have hεd : ε < dl EB EA / 2 := lt_of_le_of_lt he1 h3
  exact hmain ε he0 he1 P P0 hc hgap hW zc hinj hsupp hmu (fun j r => sin (θ j r) ^ 2)
    (fun j r => (corrected_prob_mem hJ hd he0 hεJ hεd (ha j r) (hb j r)).2) fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj

end H2Sel
end ASQCI
