import Mathlib
import ASQCI.Core.Setting
import ASQCI.H2.PairBlock

/-!
# H2 chain, finite coupling: perturbation bounds (Appendix C.2, "Finite coupling")

Proposition `prop:h2-pooling-advantage`, finite-coupling part.  Proved here (all hypotheses explicit):

* `angle_bound`, `q_interval` : corrected angles lie in `dθ = ½ arcsin(ε/Ω)` of `θ_g` (mod π) and
  `0 < q_- ≤ q_+ < 1/2` from `ε < J`, `ε < δ/2`;
* `grad_pert` : `|⟨ψ,[V,A]ψ⟩| ≤ 2ε` for `‖V‖ ≤ ε`, `‖A‖ ≤ 1`;
* `width_le`, `gap_ge` : Weyl bounds `W ≤ W₀ + 2ε`, `Δ ≥ Δ₀ - 2ε` for `Close P P0 ε`
  (i.e. `‖H - H₀‖ ≤ ε`), proved from Rayleigh/min-max arguments;
* `sin_alpha_le` : `√(1-|⟨g⁰|g⟩|²) = ‖g - ⟨g⁰,g⟩g⁰‖ ≤ ε/(Δ_loc - ε)` (needs `Δ_loc ≤ Δ₀`, `ε < Δ_loc`);
* `omitW_upper`, `omitW_lower` : `M ≤ (√U+t)²`, `M ≥ [√(1-t²)√L - t]₊²` for any no-hit `f ∈ [0,1]`;
* `exists_dl_star` : continuity at `ε = 0` + `‖V(d_ℓ)‖ → 0` give a finite `d_ℓ*`.

The group bounds `U`, `L_j` are proved in `GroupBounds` (they require the zero-coupling ADAPT trajectory
model); continuity of the explicit ratio `F(ε)` at `0` with `F(0) < 1` is a hypothesis of
`exists_dl_star`.
-/

open scoped InnerProductSpace
open Matrix Real Filter Topology ASQCI.H2Pair

namespace ASQCI
namespace H2Pert

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- `dθ = ½ arcsin(ε/Ω)`. -/
noncomputable def dth (EB EA J ε : ℝ) : ℝ := arcsin (ε / Om EB EA J) / 2
/-- `q_- = sin²(θ_g - dθ)`. -/
noncomputable def qm (EB EA J ε : ℝ) : ℝ := sin (thg EB EA J - dth EB EA J ε) ^ 2
/-- `q_+ = sin²(θ_g + dθ)`. -/
noncomputable def qp (EB EA J ε : ℝ) : ℝ := sin (thg EB EA J + dth EB EA J ε) ^ 2

/-- `0 < q_- ≤ q_+ < 1/2` from `0 ≤ ε < J` and `ε < δ/2` (paper, after Eq. h2-corrected-probability-interval). -/
theorem q_interval {EB EA J ε : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) (he : 0 ≤ ε)
    (hεJ : ε < J) (hεd : ε < dl EB EA / 2) :
    0 < qm EB EA J ε ∧ qm EB EA J ε ≤ qp EB EA J ε ∧ qp EB EA J ε < 1 / 2 := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hpi := Real.pi_pos
  have hs2 := sin_two_thg hJ hd
  have hc2 := cos_two_thg hJ hd
  have hg0 : 0 < thg EB EA J := by
    unfold thg; have := Real.arctan_pos.mpr (div_pos hJ hd); linarith
  have hg1 := thg_lt hJ hd
  have hεO : ε / Om EB EA J < J / Om EB EA J := div_lt_div_of_pos_right hεJ hO
  have hεO2 : ε / Om EB EA J < dl EB EA / Om EB EA J :=
    div_lt_div_of_pos_right (by linarith) hO
  have e1 : arcsin (J / Om EB EA J) = 2 * thg EB EA J := by
    rw [← hs2]; exact Real.arcsin_sin (by linarith) (by linarith)
  have e2 : arcsin (dl EB EA / Om EB EA J) = Real.pi / 2 - 2 * thg EB EA J := by
    have : dl EB EA / Om EB EA J = sin (Real.pi / 2 - 2 * thg EB EA J) := by
      rw [Real.sin_pi_div_two_sub, hc2]
    rw [this]; exact Real.arcsin_sin (by linarith) (by linarith)
  have hε0 : 0 ≤ ε / Om EB EA J := by positivity
  have hJle : J / Om EB EA J ≤ 1 := by
    rw [div_le_one hO]
    have := Om_sq (EB := EB) (EA := EA) (J := J)
    nlinarith [Real.sqrt_nonneg (dl EB EA ^ 2 + J ^ 2)]
  have hdle : dl EB EA / Om EB EA J ≤ 1 := by
    rw [div_le_one hO]
    have := Om_sq (EB := EB) (EA := EA) (J := J)
    nlinarith [Real.sqrt_nonneg (dl EB EA ^ 2 + J ^ 2)]
  have a1 : arcsin (ε / Om EB EA J) < 2 * thg EB EA J := by
    rw [← e1]; exact Real.arcsin_lt_arcsin (by linarith) hεO hJle
  have a2 : arcsin (ε / Om EB EA J) < Real.pi / 2 - 2 * thg EB EA J := by
    rw [← e2]; exact Real.arcsin_lt_arcsin (by linarith) hεO2 hdle
  have a0 : 0 ≤ arcsin (ε / Om EB EA J) := Real.arcsin_nonneg.mpr hε0
  have hdt : dth EB EA J ε = arcsin (ε / Om EB EA J) / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold qm
    have : 0 < sin (thg EB EA J - dth EB EA J ε) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  · unfold qm qp
    have hl : 0 ≤ sin (thg EB EA J - dth EB EA J ε) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have : sin (thg EB EA J - dth EB EA J ε) ≤ sin (thg EB EA J + dth EB EA J ε) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    nlinarith
  · unfold qp
    rw [Real.sin_sq_eq_half_sub]
    have : 0 < cos (2 * (thg EB EA J + dth EB EA J ε)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith

/-- Angle bound (paper Eq. h2-corrected-probability-interval): if `sin² x ≤ ε/Ω < 1/2` and
`|sin 2x| ≤ ε/Ω` then, modulo `π`, `|x| ≤ ½ arcsin(ε/Ω)`. -/
theorem angle_bound {Ω ε x : ℝ} (hΩ : 0 < Ω) (_he : 0 ≤ ε) (hε : ε < Ω / 2)
    (h1 : sin x ^ 2 ≤ ε / Ω) (h2 : |sin (2 * x)| ≤ ε / Ω) :
    ∃ k : ℤ, |x - k * π| ≤ arcsin (ε / Ω) / 2 := by
  refine ⟨round (x / π), ?_⟩
  set k : ℤ := round (x / π) with hk
  set y := x - k * π with hy
  have hpi := Real.pi_pos
  have hr : |x / π - k| ≤ 1 / 2 := abs_sub_round (x / π)
  have hyb : |y| ≤ π / 2 := by
    have : y = (x / π - k) * π := by rw [hy]; field_simp
    rw [this, abs_mul, abs_of_pos hpi]
    nlinarith
  have hsin : sin (2 * y) = sin (2 * x) := by
    have := Real.sin_periodic.sub_int_mul_eq (x := 2 * x) k
    rw [show 2 * y = 2 * x - k * (2 * π) by rw [hy]; ring]
    exact this
  have hcos : cos (2 * y) = cos (2 * x) := by
    have := Real.cos_periodic.sub_int_mul_eq (x := 2 * x) k
    rw [show 2 * y = 2 * x - k * (2 * π) by rw [hy]; ring]
    exact this
  have hε1 : ε / Ω < 1 / 2 := by rw [div_lt_iff₀ hΩ]; linarith
  have hcpos : 0 < cos (2 * y) := by
    rw [hcos, Real.cos_two_mul, Real.cos_sq']
    nlinarith
  have hy2 : |2 * y| < π / 2 := by
    by_contra hc
    push Not at hc
    rcases abs_cases (2 * y) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hc
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [abs_le.mp hyb])
      linarith
    · rw [h] at hc
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(2 * y)) hc (by linarith [abs_le.mp hyb])
      rw [Real.cos_neg] at this
      linarith
  have hs : |sin (2 * y)| ≤ ε / Ω := by rw [hsin]; exact h2
  have key : arcsin (|sin (2 * y)|) = |2 * y| := by
    rcases abs_cases (2 * y) with ⟨h, h'⟩ | ⟨h, h'⟩
    · have : 0 ≤ sin (2 * y) := Real.sin_nonneg_of_nonneg_of_le_pi h' (by linarith)
      rw [abs_of_nonneg this, Real.arcsin_sin (by linarith) (by linarith), h]
    · have : sin (2 * y) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h'.le (by linarith [abs_lt.mp hy2])
      rw [abs_of_nonpos this, ← Real.sin_neg, Real.arcsin_sin (by linarith [abs_lt.mp hy2]) (by linarith [abs_lt.mp hy2]), h]
  have := Real.arcsin_le_arcsin hs
  rw [key] at this
  rw [abs_mul] at this
  norm_num at this
  linarith


/-- `diag(√f)` acting on a vector. -/
noncomputable def dsq (f : Z → ℝ) (v : EuclideanSpace ℂ Z) : EuclideanSpace ℂ Z :=
  WithLp.toLp 2 (fun z => ((Real.sqrt (f z) : ℝ) : ℂ) * v z)

/-- omitted weight of `v` for the no-hit function `f`: `‖diag(√f) v‖² = Σ_z f(z) |v_z|²`. -/
noncomputable def omitW (f : Z → ℝ) (v : EuclideanSpace ℂ Z) : ℝ := ∑ z, f z * ‖v z‖ ^ 2

omit [DecidableEq Z] in
lemma omitW_eq (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) (v : EuclideanSpace ℂ Z) :
    omitW f v = ‖dsq f v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [dsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, Real.sq_sqrt (hf z)]

omit [Fintype Z] [DecidableEq Z] in
lemma dsq_add (f : Z → ℝ) (v w : EuclideanSpace ℂ Z) : dsq f (v + w) = dsq f v + dsq f w := by
  ext z; simp [dsq, mul_add]

omit [Fintype Z] [DecidableEq Z] in
lemma dsq_sub (f : Z → ℝ) (v w : EuclideanSpace ℂ Z) : dsq f (v - w) = dsq f v - dsq f w := by
  ext z; simp [dsq, mul_sub]

omit [Fintype Z] [DecidableEq Z] in
lemma dsq_smul (f : Z → ℝ) (c : ℂ) (v : EuclideanSpace ℂ Z) : dsq f (c • v) = c • dsq f v := by
  ext z; simp [dsq]; ring

omit [DecidableEq Z] in
/-- `diag(√f)` is a contraction when `0 ≤ f ≤ 1`. -/
lemma norm_dsq_le (f : Z → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (v : EuclideanSpace ℂ Z) : ‖dsq f v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← omitW_eq f hf0, EuclideanSpace.norm_sq_eq]
  unfold omitW
  refine Finset.sum_le_sum fun z _ => ?_
  nlinarith [sq_nonneg ‖v z‖, hf1 z, hf0 z]

omit [DecidableEq Z] in
/-- Pythagoras: `‖g‖² = |⟨g0,g⟩|² + ‖g - ⟨g0,g⟩ g0‖²` for unit `g0`.  So
`‖g - ⟨g0,g⟩g0‖ = √(1-|⟨g0,g⟩|²)` (= sin α) for unit `g`. -/
lemma pyth {g g0 : EuclideanSpace ℂ Z} (hg0 : ‖g0‖ = 1) :
    ‖g‖ ^ 2 = ‖inner ℂ g0 g‖ ^ 2 + ‖g - inner ℂ g0 g • g0‖ ^ 2 := by
  set c := inner ℂ g0 g with hc
  have h0 : inner ℂ g0 (g - c • g0) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hg0]
    simp [hc]
  have h1 : inner ℂ (c • g0) (g - c • g0) = 0 := by
    rw [inner_smul_left, h0]; simp
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • g0) (g - c • g0) h1
  rw [add_sub_cancel, norm_smul, hg0] at this
  nlinarith [this]

omit [DecidableEq Z] in
/-- Omitted-weight bounds (paper Eq. h2-actual-missing-weight-bounds). `g0` is the reference
ground state, `g` the actual one with `‖g - ⟨g0,g⟩g0‖ ≤ t`; `f ∈ [0,1]` any no-hit function. -/
theorem omitW_upper (f : Z → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    {g g0 : EuclideanSpace ℂ Z} (hg : ‖g‖ = 1) (hg0 : ‖g0‖ = 1) {t U : ℝ}
    (ht : ‖g - inner ℂ g0 g • g0‖ ≤ t) (hU : omitW f g0 ≤ U) :
    omitW f g ≤ (Real.sqrt U + t) ^ 2 := by
  have hU0 : 0 ≤ U := le_trans (Finset.sum_nonneg fun z _ => mul_nonneg (hf0 z) (sq_nonneg _)) hU
  have hc : ‖inner ℂ g0 g‖ ≤ 1 := by
    have := pyth (g := g) hg0; rw [hg] at this; nlinarith [sq_nonneg ‖g - inner ℂ g0 g • g0‖, norm_nonneg (inner ℂ g0 g)]
  set c := inner ℂ g0 g
  have hsplit : g = c • g0 + (g - c • g0) := by abel
  have h1 : ‖dsq f g‖ ≤ ‖c‖ * ‖dsq f g0‖ + t := by
    calc ‖dsq f g‖ = ‖c • dsq f g0 + dsq f (g - c • g0)‖ := by
            rw [← dsq_smul, ← dsq_add, ← hsplit]
      _ ≤ ‖c • dsq f g0‖ + ‖dsq f (g - c • g0)‖ := norm_add_le _ _
      _ ≤ ‖c‖ * ‖dsq f g0‖ + t := by
            rw [norm_smul]
            have := norm_dsq_le f hf0 hf1 (g - c • g0)
            linarith
  have h2 : ‖dsq f g0‖ ≤ Real.sqrt U := by
    apply Real.le_sqrt_of_sq_le
    rw [← omitW_eq f hf0]; exact hU
  have h3 : ‖dsq f g‖ ≤ Real.sqrt U + t := by
    have := norm_nonneg (dsq f g0)
    nlinarith
  rw [omitW_eq f hf0]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

omit [DecidableEq Z] in
theorem omitW_lower (f : Z → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    {g g0 : EuclideanSpace ℂ Z} (hg : ‖g‖ = 1) (hg0 : ‖g0‖ = 1) {t L : ℝ}
    (ht : ‖g - inner ℂ g0 g • g0‖ ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ omitW f g0) :
    (max (Real.sqrt (1 - t ^ 2) * Real.sqrt L - t) 0) ^ 2 ≤ omitW f g := by
  set c := inner ℂ g0 g
  have hpy := pyth (g := g) hg0
  rw [hg] at hpy
  have hc2 : 1 - t ^ 2 ≤ ‖c‖ ^ 2 := by
    have : ‖g - c • g0‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    linarith
  have hc : Real.sqrt (1 - t ^ 2) ≤ ‖c‖ := by
    apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hc2⟩
  have hsplit : g0 = g0 := rfl
  have h1 : ‖c‖ * ‖dsq f g0‖ - t ≤ ‖dsq f g‖ := by
    have e : c • dsq f g0 = dsq f g - dsq f (g - c • g0) := by
      rw [← dsq_smul, ← dsq_sub]; congr 1; abel
    have : ‖c • dsq f g0‖ ≤ ‖dsq f g‖ + ‖dsq f (g - c • g0)‖ := by
      rw [e]; exact norm_sub_le _ _
    rw [norm_smul] at this
    have := norm_dsq_le f hf0 hf1 (g - c • g0)
    linarith
  have h2 : Real.sqrt L ≤ ‖dsq f g0‖ := by
    apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [← omitW_eq f hf0]; exact hL
  have h3 : Real.sqrt (1 - t ^ 2) * Real.sqrt L - t ≤ ‖dsq f g‖ := by
    have := mul_le_mul hc h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    linarith
  have h4 : max (Real.sqrt (1 - t ^ 2) * Real.sqrt L - t) 0 ≤ ‖dsq f g‖ :=
    max_le h3 (norm_nonneg _)
  rw [omitW_eq f hf0]
  exact pow_le_pow_left₀ (le_max_right _ _) h4 2



/-- `P.H - P0.H` has operator norm `≤ ε` (the perturbation `V`, `‖V‖ ≤ ε`). -/
def Close (P P0 : Setting Z) (ε : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ Z, ‖Matrix.toEuclideanLin (P.H - P0.H) v‖ ≤ ε * ‖v‖

lemma Close.symm {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) : Close P0 P ε := by
  intro v
  have : Matrix.toEuclideanLin (P0.H - P.H) v = -Matrix.toEuclideanLin (P.H - P0.H) v := by
    rw [← neg_sub, map_neg]; rfl
  rw [this, norm_neg]; exact h v

lemma qf_sub_le {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) (v : EuclideanSpace ℂ Z) :
    qf P.H v ≤ qf P0.H v + ε * ‖v‖ ^ 2 := by
  have e : qf P.H v - qf P0.H v =
      RCLike.re (inner ℂ v (Matrix.toEuclideanLin (P.H - P0.H) v)) := by
    unfold qf
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
  have h1 : RCLike.re (inner ℂ v (Matrix.toEuclideanLin (P.H - P0.H) v)) ≤ ε * ‖v‖ ^ 2 := by
    calc _ ≤ ‖inner ℂ v (Matrix.toEuclideanLin (P.H - P0.H) v)‖ := RCLike.re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (P.H - P0.H) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
      _ = ε * ‖v‖ ^ 2 := by ring
  linarith

section
variable [Nontrivial Z]

lemma E0_le_E0 {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) : P.E0 ≤ P0.E0 + ε := by
  have h1 := (P.rayleigh_bounds P0.g).1
  have h2 := qf_sub_le h P0.g
  have h3 : qf P0.H P0.g = P0.E0 := by
    unfold qf
    rw [P0.H_g, inner_smul_right, inner_self_eq_norm_sq_to_K, P0.norm_g]; simp
  rw [P0.norm_g] at h1 h2
  nlinarith

lemma Emax_le_Emax {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) : P.Emax ≤ P0.Emax + ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset Z))
    Finset.univ_nonempty P.lam
  have e : P.Emax = P.lam i := hi
  have h1 := (P0.rayleigh_bounds (P.b i)).2
  have h2 := qf_sub_le h (P.b i)
  have h3 : qf P.H (P.b i) = P.lam i := by
    unfold qf
    rw [P.toEuclideanLin_b, inner_smul_right, inner_self_eq_norm_sq_to_K, P.b.orthonormal.1 i]; simp
  have hn : ‖P.b i‖ = 1 := P.b.orthonormal.1 i
  rw [hn] at h1 h2
  rw [e]; nlinarith

/-- Weyl-type bound on the width: `W ≤ W₀ + 2ε`. -/
theorem width_le {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) : P.width ≤ P0.width + 2 * ε := by
  have := Emax_le_Emax h
  have := E0_le_E0 h.symm
  unfold Setting.width; linarith

/-- If `a ≠ 0 ∨ c ≠ 0` can be chosen to satisfy a linear constraint. -/
lemma exists_ortho (x y : ℂ) : ∃ a c : ℂ, (a ≠ 0 ∨ c ≠ 0) ∧ a * x + c * y = 0 := by
  by_cases hx : x = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx]⟩
  · exact ⟨y, -x, Or.inr (neg_ne_zero.mpr hx), by ring⟩

/-- Weyl-type bound on the gap: `Δ ≥ Δ₀ - 2ε`. -/
theorem gap_ge {P P0 : Setting Z} {ε : ℝ} (h : Close P P0 ε) : P0.gap - 2 * ε ≤ P.gap := by
  obtain ⟨j, hj, hjE⟩ := P.exists_E1
  obtain ⟨a, c, hac, horth⟩ := exists_ortho (inner ℂ P0.g P.g) (inner ℂ P0.g (P.b j))
  set v : EuclideanSpace ℂ Z := a • P.g + c • P.b j with hv
  have hov : inner ℂ P0.g v = 0 := by
    rw [hv, inner_add_right, inner_smul_right, inner_smul_right]
    exact horth
  have hcoef : ∀ i, inner ℂ (P.b i) v =
      (if i = P.i0 then a else 0) + (if i = j then c else 0) := by
    intro i
    have hgdef : P.g = P.b P.i0 := rfl
    rw [hv, inner_add_right, inner_smul_right, inner_smul_right, hgdef]
    by_cases h1 : i = P.i0
    · rw [h1]
      have hne : P.i0 ≠ j := fun e => hj e.symm
      simp [hne, P.b.orthonormal.1 P.i0, P.b.inner_eq_zero hne, inner_self_eq_norm_sq_to_K]
    · by_cases h2 : i = j
      · rw [h2]
        simp [← h2, h1, inner_self_eq_norm_sq_to_K]
      · simp [h1, h2]
  have hvne : 0 < ‖v‖ ^ 2 := by
    have hs := sum_sq_inner P.b v
    rw [← hs]
    rcases hac with ha | hc
    · have : 0 < ‖inner ℂ (P.b P.i0) v‖ ^ 2 := by
        rw [hcoef]; simp [hj.symm, ha]
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖inner ℂ (P.b i) v‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ P.i0))
    · have : 0 < ‖inner ℂ (P.b j) v‖ ^ 2 := by
        rw [hcoef]; simp [hj, hc]
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖inner ℂ (P.b i) v‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hq : qf P.H v ≤ P.E1 * ‖v‖ ^ 2 := by
    rw [P.qf_H, ← sum_sq_inner P.b v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i = P.i0
    · have : P.lam i = P.E0 := by rw [h1]; rfl
      rw [this]
      exact mul_le_mul_of_nonneg_right P.E0_lt_E1.le (sq_nonneg _)
    · by_cases h2 : i = j
      · subst h2; rw [hjE]
      · rw [hcoef]; simp [h1, h2]
  have hg := P0.gap_bound v
  rw [hov] at hg
  have := qf_sub_le h.symm v
  simp only [norm_zero] at hg
  have hmain : P0.gap * ‖v‖ ^ 2 ≤ (P.E1 + ε - P0.E0) * ‖v‖ ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right hmain hvne
  unfold Setting.gap at *
  linarith [E0_le_E0 h]

end

theorem sin_alpha_le [Nontrivial Z] {P P0 : Setting Z} {ε Δl : ℝ} (h : Close P P0 ε)
    (hε0 : 0 ≤ ε) (hΔ : Δl ≤ P0.gap) (hεΔ : ε < Δl) :
    ‖P.g - inner ℂ P0.g P.g • P0.g‖ ≤ ε / (Δl - ε) := by
  set g := P.g with hgdef
  set g0 := P0.g with hg0def
  set c := inner ℂ g0 g with hc
  set u := g - c • g0 with hu
  have hn : ‖g‖ = 1 := P.norm_g
  have hn0 : ‖g0‖ = 1 := P0.norm_g
  have hu0 : inner ℂ g0 u = 0 := by
    rw [hu, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn0]
    simp [hc]
  have hug0 : inner ℂ u g0 = 0 := by
    rw [← inner_conj_symm, hu0]; simp
  have hdec : g = u + c • g0 := by simp [hu]
  have hug : inner ℂ u g = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hdec]
    rw [inner_add_right, inner_smul_right, hug0, inner_self_eq_norm_sq_to_K]; simp
  -- ground state equations
  have hHg : Matrix.toEuclideanLin P.H g = (P.E0 : ℂ) • g := P.H_g
  have hH0g0 : Matrix.toEuclideanLin P0.H g0 = (P0.E0 : ℂ) • g0 := P0.H_g
  have hsplit : Matrix.toEuclideanLin P.H g =
      Matrix.toEuclideanLin P0.H u + (c * (P0.E0 : ℂ)) • g0
        + Matrix.toEuclideanLin (P.H - P0.H) g := by
    have : Matrix.toEuclideanLin P.H g = Matrix.toEuclideanLin P0.H g
        + Matrix.toEuclideanLin (P.H - P0.H) g := by
      rw [map_sub, LinearMap.sub_apply]; abel
    rw [this]
    congr 1
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, hH0g0, smul_smul]
  have key : inner ℂ u (Matrix.toEuclideanLin P.H g) =
      inner ℂ u (Matrix.toEuclideanLin P0.H u) + inner ℂ u (Matrix.toEuclideanLin (P.H - P0.H) g) := by
    rw [hsplit, inner_add_right, inner_add_right, inner_smul_right, hug0]; simp
  have kre := congrArg RCLike.re key
  have hVg : RCLike.re (inner ℂ u (Matrix.toEuclideanLin (P.H - P0.H) g)) ≥ -(ε * ‖u‖) := by
    have : ‖inner ℂ u (Matrix.toEuclideanLin (P.H - P0.H) g)‖ ≤ ε * ‖u‖ := by
      calc _ ≤ ‖u‖ * ‖Matrix.toEuclideanLin (P.H - P0.H) g‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (ε * ‖g‖) := mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)
        _ = ε * ‖u‖ := by rw [hn]; ring
    have h2 := RCLike.abs_re_le_norm (inner ℂ u (Matrix.toEuclideanLin (P.H - P0.H) g))
    have h3 := neg_abs_le (RCLike.re (inner ℂ u (Matrix.toEuclideanLin (P.H - P0.H) g)))
    linarith
  have hgap := P0.gap_bound u
  have : ‖inner ℂ P0.g u‖ = 0 := by rw [← hg0def, hu0]; simp
  rw [this] at hgap
  have hE := E0_le_E0 h
  have key2 : inner ℂ u (Matrix.toEuclideanLin P.H g) = ((P.E0 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hHg, inner_smul_right, hug]; push_cast; ring
  rw [key2] at key
  have kre := congrArg RCLike.re key
  have hre : RCLike.re (((P.E0 * ‖u‖ ^ 2 : ℝ) : ℂ)) = P.E0 * ‖u‖ ^ 2 := Complex.ofReal_re _
  rw [hre, map_add] at kre
  have hq : RCLike.re (inner ℂ u (Matrix.toEuclideanLin P0.H u)) = qf P0.H u := rfl
  rw [hq] at kre
  have hr := norm_nonneg u
  have hpos : 0 < Δl - ε := by linarith
  rw [le_div_iff₀ hpos]
  by_cases hz : ‖u‖ = 0
  · rw [hz]; linarith
  · have hrp : 0 < ‖u‖ := lt_of_le_of_ne hr (Ne.symm hz)
    have h5 : (Δl - ε) * ‖u‖ ^ 2 ≤ ε * ‖u‖ := by nlinarith [sq_nonneg ‖u‖]
    nlinarith

/-! ### Gradient perturbation -/

/-- `|⟨ψ,[V,A]ψ⟩| ≤ 2ε` for `‖V‖ ≤ ε`, `‖A‖ ≤ 1`, unit `ψ`. -/
theorem grad_pert {V A : Matrix Z Z ℂ} {ε : ℝ}
    (hV : ∀ v : EuclideanSpace ℂ Z, ‖Matrix.toEuclideanLin V v‖ ≤ ε * ‖v‖)
    (hA : ∀ v : EuclideanSpace ℂ Z, ‖Matrix.toEuclideanLin A v‖ ≤ ‖v‖)
    {ψ : EuclideanSpace ℂ Z} (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ ψ (Matrix.toEuclideanLin (V * A - A * V) ψ)‖ ≤ 2 * ε := by
  have m1 : Matrix.toEuclideanLin (V * A) = Matrix.toEuclideanLin V ∘ₗ Matrix.toEuclideanLin A :=
    Matrix.toLpLin_mul _ _ _ _ _
  have m2 : Matrix.toEuclideanLin (A * V) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin V :=
    Matrix.toLpLin_mul _ _ _ _ _
  rw [map_sub, LinearMap.sub_apply, m1, m2, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_sub_right]
  have b1 : ‖inner ℂ ψ (Matrix.toEuclideanLin V (Matrix.toEuclideanLin A ψ))‖ ≤ ε := by
    calc _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanLin V (Matrix.toEuclideanLin A ψ)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (ε * ‖Matrix.toEuclideanLin A ψ‖) := by
          rw [hψ]; exact mul_le_mul_of_nonneg_left (hV _) (by norm_num)
      _ ≤ 1 * (ε * 1) := by
          have h0 : 0 ≤ ε := by
            have := hV ψ; rw [hψ] at this; linarith [norm_nonneg (Matrix.toEuclideanLin V ψ)]
          have := hA ψ; rw [hψ] at this
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this h0) (by norm_num)
      _ = ε := by ring
  have b2 : ‖inner ℂ ψ (Matrix.toEuclideanLin A (Matrix.toEuclideanLin V ψ))‖ ≤ ε := by
    calc _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin V ψ)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖Matrix.toEuclideanLin V ψ‖ := by
          rw [hψ]; exact mul_le_mul_of_nonneg_left (hA _) (by norm_num)
      _ ≤ 1 * (ε * 1) := by
          have := hV ψ; rw [hψ] at this
          exact mul_le_mul_of_nonneg_left this (by norm_num)
      _ = ε := by ring
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * ε := by linarith

/-! ### From continuity at `ε = 0` to a finite threshold `d_ℓ*` -/

/-- If the sufficient ratio `F(ε)` is `< 1` at `ε = 0` and continuous there (from the right), and
`ρ > 0` is the selection radius, then there is `ε* ∈ (0,ρ)` with `F < 1` on `[0, ε*]`; if moreover the
coupling norm `‖V(d)‖ → 0` as `d → ∞`, there is a finite `d*` with `‖V(d)‖ ≤ ε*` (hence all
conditions hold) for all `d ≥ d*`. -/
theorem exists_dl_star {F : ℝ → ℝ} (hF : ContinuousWithinAt F (Set.Ici 0) 0) (h0 : F 0 < 1)
    {ρ : ℝ} (hρ : 0 < ρ) {Vn : ℝ → ℝ} (hV : Tendsto Vn atTop (𝓝 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧ (∀ ε, 0 ≤ ε → ε ≤ εs → F ε < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs ∧ F (Vn d) < 1 := by
  have hev : ∀ᶠ ε in 𝓝[Set.Ici 0] (0 : ℝ), F ε < 1 := hF.eventually (gt_mem_nhds h0 |>.mono fun _ h => h) 
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set εs := min (r / 2) (ρ / 2) with hes
  have hes0 : 0 < εs := lt_min (by linarith) (by linarith)
  have hes1 : εs < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hes2 : εs < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hFs : ∀ ε, 0 ≤ ε → ε ≤ εs → F ε < 1 := by
    intro ε h1 h2
    have : ε ∈ Metric.ball (0 : ℝ) r ∩ Set.Ici 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h1]; linarith, h1⟩
    exact hrF this
  refine ⟨εs, hes0, hes1, hFs, ?_⟩
  have := (hV.eventually (Iic_mem_nhds hes0)) 
  obtain ⟨D, hD⟩ := eventually_atTop.mp this
  exact ⟨D, fun d hd => ⟨hD d hd, hFs _ (hVn d) (hD d hd)⟩⟩

/-- Monotonicity of the advantage ratio in the bounds (`W ≤ Wb`, `Δ ≥ Δb > 0`,
`M_pool ≤ Mu`, `M_single ≥ Ml > 0`, all nonnegative). -/
theorem ratio_le {W Wb Δ Δb Mp Mu Ms Ml : ℝ} (hW : W ≤ Wb) (hΔ : Δb ≤ Δ) (hΔb : 0 < Δb)
    (hMp0 : 0 ≤ Mp) (hMp : Mp ≤ Mu) (hMs : Ml ≤ Ms) (hMl : 0 < Ml) (hW0 : 0 ≤ W) :
    W * Mp / (Δ * Ms) ≤ Wb * Mu / (Δb * Ml) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le hΔb hΔ
  have hMs0 : 0 < Ms := lt_of_lt_of_le hMl hMs
  rw [div_le_div_iff₀ (mul_pos hΔ0 hMs0) (mul_pos hΔb hMl)]
  have h1 : W * Mp ≤ Wb * Mu := mul_le_mul hW hMp hMp0 (le_trans hW0 hW)
  have h2 : Δb * Ml ≤ Δ * Ms := mul_le_mul hΔ hMs hMl.le hΔ0.le
  have h3 : 0 ≤ W * Mp := mul_nonneg hW0 hMp0
  nlinarith [mul_pos hΔb hMl]

end H2Pert
end ASQCI
