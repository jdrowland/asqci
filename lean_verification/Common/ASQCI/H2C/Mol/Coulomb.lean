import ASQCI.H2C.Mol.Gauss

/-!
# Coulomb integrals of Gaussians

Uniform bounds and `O(1/R)` decay of the nuclear-attraction and two-electron Coulomb integrals of Gaussians and
of contracted Gaussians (`sfun`), and the corresponding statements for the normalized orbitals `chi`.
-/
open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real Metric
namespace ASQCI.H2C.Mol

theorem integral_gauss {a : ℝ} (ha : 0 < a) (A : R3) :
    ∫ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) = (π / a) ^ (3 / 2 : ℝ) := by
  rw [integral_sub_right_eq_self (fun x : R3 => Real.exp (-a * ‖x‖ ^ 2)), integral_gauss0 ha]

/-- the truncated Coulomb singularity `1_{‖y‖<1}/‖y‖` -/
noncomputable def ind0 (y : R3) : ℝ := (ball (0 : R3) 1).indicator (fun x => ‖x‖⁻¹) y

lemma ind0_nonneg (y : R3) : 0 ≤ ind0 y := by
  unfold ind0; apply Set.indicator_nonneg; intro x _; positivity

lemma ind0_of_lt {y : R3} (h : ‖y‖ < 1) : ind0 y = ‖y‖⁻¹ := by
  unfold ind0; rw [Set.indicator_of_mem (by simpa using h)]

lemma ind0_of_ge {y : R3} (h : 1 ≤ ‖y‖) : ind0 y = 0 := by
  unfold ind0; rw [Set.indicator_of_notMem (by simpa using h)]

lemma measurable_ind0 : Measurable ind0 := by
  unfold ind0
  exact (measurable_norm.inv).indicator measurableSet_ball

theorem integrable_ind0 : Integrable ind0 := by
  unfold ind0
  rw [integrable_indicator_iff measurableSet_ball]
  have hd : 1 ≤ Module.finrank ℝ R3 := by simp [finrank_euclideanSpace]
  have hα : (1 : ℝ) < Module.finrank ℝ R3 := by simp [finrank_euclideanSpace]
  have := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure R3)) (E := R3) (F := ℝ) hd
    (f := fun x : R3 => ‖x‖⁻¹) (C := 1) (α := 1) (r := 1) hα
    (Filter.Eventually.of_forall fun x => by
      simp [Real.rpow_neg_one])
    (measurable_norm.inv).aestronglyMeasurable
  exact this

/-- `∫ 1_{‖y‖<1}/‖y‖` -/
noncomputable def cB : ℝ := ∫ y : R3, ind0 y

lemma cB_nonneg : 0 ≤ cB := integral_nonneg ind0_nonneg

lemma integrable_ind0_shift (C : R3) : Integrable (fun x : R3 => ind0 (x - C)) :=
  integrable_ind0.comp_sub_right C

lemma integral_ind0_shift (C : R3) : ∫ x : R3, ind0 (x - C) = cB :=
  integral_sub_right_eq_self ind0 C

/-- `exp` of a Gaussian is `≤ 1` -/
lemma gaussf_le_one (p : ℝ) (hp : 0 < p) (P x : R3) : Real.exp (-p * ‖x - P‖ ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - P‖]

lemma measurable_gaussf (p : ℝ) (P : R3) : Measurable (fun x : R3 => Real.exp (-p * ‖x - P‖ ^ 2)) := by
  fun_prop


lemma exp_neg_le_inv {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    Real.exp (-(c * D ^ 2)) ≤ 1 / (2 * Real.sqrt c * D) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : 2 * Real.sqrt c * D ≤ 1 + c * D ^ 2 := by
    have := Real.sq_sqrt hc.le
    nlinarith [sq_nonneg (1 - Real.sqrt c * D)]
  have h2 : 1 + c * D ^ 2 ≤ Real.exp (c * D ^ 2) := by linarith [Real.add_one_le_exp (c * D ^ 2)]
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma gaussf_div_le_one (p : ℝ) (hp : 0 < p) (P C x : R3) :
    Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ Real.exp (-p * ‖x - P‖ ^ 2) + ind0 (x - C) := by
  have hg0 := Real.exp_pos (-p * ‖x - P‖ ^ 2)
  have hg1 := gaussf_le_one p hp P x
  have hi := ind0_nonneg (x - C)
  by_cases h : ‖x - C‖ < 1
  · rw [ind0_of_lt h]
    have : Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ ‖x - C‖⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hg1
    linarith
  · push Not at h
    rw [ind0_of_ge h]
    have : Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ Real.exp (-p * ‖x - P‖ ^ 2) :=
      div_le_self hg0.le h
    linarith

lemma gaussf_div_le_far (p : ℝ) (hp : 0 < p) (P C x : R3) (hD : 0 < ‖P - C‖) :
    Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤
      (2 / ‖P - C‖) * Real.exp (-p * ‖x - P‖ ^ 2) +
      Real.exp (-(p / 8) * ‖P - C‖ ^ 2) * Real.exp (-(p / 2) * ‖x - P‖ ^ 2) +
      Real.exp (-(p / 4) * ‖P - C‖ ^ 2) * ind0 (x - C) := by
  set D := ‖P - C‖ with hDdef
  have hg0 := Real.exp_pos (-p * ‖x - P‖ ^ 2)
  have hg1 := gaussf_le_one p hp P x
  have hi := ind0_nonneg (x - C)
  have e1 := Real.exp_pos (-(p / 8) * D ^ 2)
  have e2 := Real.exp_pos (-(p / 4) * D ^ 2)
  have e3 := Real.exp_pos (-(p / 2) * ‖x - P‖ ^ 2)
  by_cases h : D / 2 ≤ ‖x - C‖
  · have : Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ (2 / D) * Real.exp (-p * ‖x - P‖ ^ 2) := by
      rw [div_eq_mul_inv, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hg0.le
      have : ‖x - C‖⁻¹ ≤ (D / 2)⁻¹ := inv_anti₀ (by positivity) h
      calc ‖x - C‖⁻¹ ≤ (D / 2)⁻¹ := this
        _ = 2 / D := by rw [inv_div]
    have := mul_nonneg e1.le e3.le
    have := mul_nonneg e2.le hi
    linarith
  · push Not at h
    have hs : D / 2 ≤ ‖x - P‖ := by
      have : D ≤ ‖x - P‖ + ‖x - C‖ := by
        calc D = ‖(x - C) - (x - P)‖ := by rw [hDdef]; congr 1; abel
          _ ≤ ‖x - C‖ + ‖x - P‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    have hs2 : D ^ 2 / 4 ≤ ‖x - P‖ ^ 2 := by nlinarith [norm_nonneg (x - P)]
    have hexp : Real.exp (-p * ‖x - P‖ ^ 2) ≤ Real.exp (-(p / 4) * D ^ 2) := by
      apply Real.exp_le_exp.2; nlinarith
    have hexp2 : Real.exp (-p * ‖x - P‖ ^ 2) ≤
        Real.exp (-(p / 8) * D ^ 2) * Real.exp (-(p / 2) * ‖x - P‖ ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    by_cases h1 : ‖x - C‖ < 1
    · rw [ind0_of_lt h1]
      have : Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤
          Real.exp (-(p / 4) * D ^ 2) * ‖x - C‖⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 / D) hg0.le
      have := mul_nonneg e1.le e3.le
      linarith
    · push Not at h1
      rw [ind0_of_ge h1]
      have : Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ Real.exp (-p * ‖x - P‖ ^ 2) :=
        div_le_self hg0.le h1
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 / D) hg0.le
      linarith


/-- explicit constants -/
noncomputable def Kc (p : ℝ) : ℝ :=
  2 * (π / p) ^ (3 / 2 : ℝ) + (π / (p / 2)) ^ (3 / 2 : ℝ) / (2 * Real.sqrt (p / 8)) +
    cB / (2 * Real.sqrt (p / 4))

noncomputable def Kc' (p : ℝ) : ℝ := (π / p) ^ (3 / 2 : ℝ) + cB

lemma Kc_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ Kc p := by
  unfold Kc; have := cB_nonneg; positivity

lemma Kc'_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ Kc' p := by
  unfold Kc'; have := cB_nonneg; positivity

/-- integrability of a Gaussian times the Coulomb kernel -/
theorem integrable_gauss_coulomb {p : ℝ} (hp : 0 < p) (P C : R3) :
    Integrable (fun x : R3 => Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖) := by
  refine ((integrable_gauss hp P).add (integrable_ind0_shift C)).mono' ?_ ?_
  · exact ((measurable_gaussf p P).div (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact gaussf_div_le_one p hp P C x

theorem integral_gauss_coulomb_nonneg (p : ℝ) (P C : R3) :
    0 ≤ ∫ x : R3, Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ :=
  integral_nonneg fun x => by positivity

/-- uniform bound -/
theorem integral_gauss_coulomb_le {p : ℝ} (hp : 0 < p) (P C : R3) :
    ∫ x : R3, Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ Kc' p := by
  calc _ ≤ ∫ x : R3, (Real.exp (-p * ‖x - P‖ ^ 2) + ind0 (x - C)) :=
        integral_mono (integrable_gauss_coulomb hp P C)
          ((integrable_gauss hp P).add (integrable_ind0_shift C)) fun x => gaussf_div_le_one p hp P C x
    _ = Kc' p := by
        rw [integral_add (integrable_gauss hp P) (integrable_ind0_shift C), integral_gauss hp,
          integral_ind0_shift]; rfl

/-- `O(1/R)` decay -/
theorem integral_gauss_coulomb_le_far {p : ℝ} (hp : 0 < p) {P C : R3} (hD : 0 < ‖P - C‖) :
    ∫ x : R3, Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - C‖ ≤ Kc p / ‖P - C‖ := by
  set D := ‖P - C‖ with hDdef
  have hp2 : 0 < p / 2 := by positivity
  have i1 := (integrable_gauss hp P).const_mul (2 / D)
  have i2 := (integrable_gauss hp2 P).const_mul (Real.exp (-(p / 8) * D ^ 2))
  have i3 := (integrable_ind0_shift C).const_mul (Real.exp (-(p / 4) * D ^ 2))
  have i12 : Integrable (fun x : R3 => (2 / D) * Real.exp (-p * ‖x - P‖ ^ 2) +
      Real.exp (-(p / 8) * D ^ 2) * Real.exp (-(p / 2) * ‖x - P‖ ^ 2)) := i1.add i2
  calc _ ≤ ∫ x : R3, ((2 / D) * Real.exp (-p * ‖x - P‖ ^ 2) +
      Real.exp (-(p / 8) * D ^ 2) * Real.exp (-(p / 2) * ‖x - P‖ ^ 2) +
      Real.exp (-(p / 4) * D ^ 2) * ind0 (x - C)) :=
        integral_mono (integrable_gauss_coulomb hp P C) (i12.add i3)
          fun x => gaussf_div_le_far p hp P C x hD
    _ = (2 / D) * (π / p) ^ (3 / 2 : ℝ) + Real.exp (-(p / 8) * D ^ 2) * (π / (p / 2)) ^ (3 / 2 : ℝ)
          + Real.exp (-(p / 4) * D ^ 2) * cB := by
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_gauss hp, integral_gauss hp2, integral_ind0_shift]
    _ ≤ Kc p / D := by
        have e1 := exp_neg_le_inv (c := p / 8) (D := D) (by positivity) hD
        have e2 := exp_neg_le_inv (c := p / 4) (D := D) (by positivity) hD
        have h1 : Real.exp (-(p / 8) * D ^ 2) = Real.exp (-((p / 8) * D ^ 2)) := by ring_nf
        have h2 : Real.exp (-(p / 4) * D ^ 2) = Real.exp (-((p / 4) * D ^ 2)) := by ring_nf
        rw [h1, h2]
        have g1 : 0 ≤ (π / (p / 2)) ^ (3 / 2 : ℝ) := by positivity
        have := cB_nonneg
        have a1 := mul_le_mul_of_nonneg_right e1 g1
        have a2 := mul_le_mul_of_nonneg_right e2 this
        unfold Kc
        have hq1 : 1 / (2 * Real.sqrt (p / 8) * D) * (π / (p / 2)) ^ (3 / 2 : ℝ)
            = (π / (p / 2)) ^ (3 / 2 : ℝ) / (2 * Real.sqrt (p / 8)) / D := by
          field_simp
        have hq2 : 1 / (2 * Real.sqrt (p / 4) * D) * cB = cB / (2 * Real.sqrt (p / 4)) / D := by
          field_simp
        have hq0 : (2 / D) * (π / p) ^ (3 / 2 : ℝ) = 2 * (π / p) ^ (3 / 2 : ℝ) / D := by ring
        rw [hq1] at a1; rw [hq2] at a2
        rw [add_div, add_div]
        linarith


/-! ### two-electron -/

/-- the potential of a Gaussian charge at `x` -/
noncomputable def gpot (q : ℝ) (Q x : R3) : ℝ := ∫ y : R3, Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖

lemma gpot_eq {q : ℝ} (Q x : R3) :
    gpot q Q x = ∫ y : R3, Real.exp (-q * ‖y - Q‖ ^ 2) / ‖y - x‖ := by
  unfold gpot; simp_rw [norm_sub_rev x]

lemma gpot_nonneg (q : ℝ) (Q x : R3) : 0 ≤ gpot q Q x :=
  integral_nonneg fun y => by positivity

lemma gpot_le {q : ℝ} (hq : 0 < q) (Q x : R3) : gpot q Q x ≤ Kc' q := by
  rw [gpot_eq]; exact integral_gauss_coulomb_le hq Q x

lemma gpot_le_far {q : ℝ} (hq : 0 < q) {Q x : R3} (h : 0 < ‖Q - x‖) :
    gpot q Q x ≤ Kc q / ‖Q - x‖ := by
  rw [gpot_eq]; exact integral_gauss_coulomb_le_far hq h

lemma integrable_gauss_coulomb_swap {q : ℝ} (hq : 0 < q) (Q x : R3) :
    Integrable (fun y : R3 => Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖) := by
  simp_rw [norm_sub_rev x]; exact integrable_gauss_coulomb hq Q x

lemma gpot_inner {p q : ℝ} (P Q x : R3) :
    ∫ y : R3, Real.exp (-p * ‖x - P‖ ^ 2) * Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖
      = Real.exp (-p * ‖x - P‖ ^ 2) * gpot q Q x := by
  unfold gpot; rw [← integral_const_mul]; congr 1; ext y; ring

theorem integrable_gauss_coulomb2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (P Q : R3) :
    Integrable (fun z : R3 × R3 =>
      Real.exp (-p * ‖z.1 - P‖ ^ 2) * Real.exp (-q * ‖z.2 - Q‖ ^ 2) / ‖z.1 - z.2‖)
      (volume : Measure (R3 × R3)) := by
  rw [Measure.volume_eq_prod]
  have hm : AEStronglyMeasurable (fun z : R3 × R3 =>
      Real.exp (-p * ‖z.1 - P‖ ^ 2) * Real.exp (-q * ‖z.2 - Q‖ ^ 2) / ‖z.1 - z.2‖)
      (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
  · have := (integrable_gauss_coulomb_swap hq Q x).const_mul (Real.exp (-p * ‖x - P‖ ^ 2))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · refine ((integrable_gauss hp P).const_mul (Kc' q)).mono' hm.norm.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only
    have : ∀ y : R3, ‖Real.exp (-p * ‖(x, y).1 - P‖ ^ 2) * Real.exp (-q * ‖(x, y).2 - Q‖ ^ 2) /
        ‖(x, y).1 - (x, y).2‖‖ = Real.exp (-p * ‖x - P‖ ^ 2) * Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖ := by
      intro y; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp_rw [this, gpot_inner]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gpot_nonneg _ _ _))]
    calc _ ≤ Real.exp (-p * ‖x - P‖ ^ 2) * Kc' q :=
          mul_le_mul_of_nonneg_left (gpot_le hq Q x) (Real.exp_pos _).le
      _ = _ := mul_comm _ _


lemma integrable_gauss_gpot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (P Q : R3) :
    Integrable (fun x : R3 => Real.exp (-p * ‖x - P‖ ^ 2) * gpot q Q x) := by
  have := (integrable_gauss_coulomb2 hp hq P Q).integral_prod_left
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  exact gpot_inner P Q x

/-- **two-electron Gaussian Coulomb integral**: integrability on `R3 × R3`, uniform bound -/
theorem integral_gauss_coulomb2_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (P Q : R3) :
    0 ≤ ∫ x : R3, ∫ y : R3, Real.exp (-p * ‖x - P‖ ^ 2) * Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖ ∧
    ∫ x : R3, ∫ y : R3, Real.exp (-p * ‖x - P‖ ^ 2) * Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖
      ≤ (π / p) ^ (3 / 2 : ℝ) * Kc' q := by
  simp_rw [gpot_inner]
  refine ⟨integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (gpot_nonneg _ _ _), ?_⟩
  calc _ ≤ ∫ x : R3, Kc' q * Real.exp (-p * ‖x - P‖ ^ 2) :=
        integral_mono (integrable_gauss_gpot hp hq P Q) ((integrable_gauss hp P).const_mul _)
          fun x => by
            simp only
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (gpot_le hq Q x) (Real.exp_pos _).le
    _ = _ := by rw [integral_const_mul, integral_gauss hp, mul_comm]

/-- **two-electron Gaussian Coulomb integral: `O(1/R)` decay** -/
theorem integral_gauss_coulomb2_le_far {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {P Q : R3}
    (hD : 0 < ‖P - Q‖) :
    ∫ x : R3, ∫ y : R3, Real.exp (-p * ‖x - P‖ ^ 2) * Real.exp (-q * ‖y - Q‖ ^ 2) / ‖x - y‖
      ≤ Kc q * Kc p / ‖P - Q‖ := by
  simp_rw [gpot_inner]
  have hi : Integrable (fun x : R3 => Kc q * (Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - Q‖)) :=
    (integrable_gauss_coulomb hp P Q).const_mul _
  calc _ ≤ ∫ x : R3, Kc q * (Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - Q‖) := by
        refine integral_mono_ae (integrable_gauss_gpot hp hq P Q) hi ?_
        filter_upwards [(Set.countable_singleton Q).ae_notMem (volume : Measure R3)] with x hx
        have hx' : x ≠ Q := by simpa using hx
        have hd : 0 < ‖Q - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx'.symm)
        have := gpot_le_far hq hd
        rw [norm_sub_rev Q x] at this
        have h0 := Real.exp_pos (-p * ‖x - P‖ ^ 2)
        calc Real.exp (-p * ‖x - P‖ ^ 2) * gpot q Q x
            ≤ Real.exp (-p * ‖x - P‖ ^ 2) * (Kc q / ‖x - Q‖) := mul_le_mul_of_nonneg_left this h0.le
          _ = _ := by ring
    _ = Kc q * ∫ x : R3, Real.exp (-p * ‖x - P‖ ^ 2) / ‖x - Q‖ := integral_const_mul _ _
    _ ≤ Kc q * (Kc p / ‖P - Q‖) :=
        mul_le_mul_of_nonneg_left (integral_gauss_coulomb_le_far hp hD) (Kc_nonneg hq)
    _ = _ := by ring


/-! ### Gaussian products -/

/-- centre of the product of two Gaussians -/
noncomputable def gc (a b : ℝ) (A B : R3) : R3 := (a + b)⁻¹ • (a • A + b • B)

lemma gauss_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B x : R3) :
    Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) =
      Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) * Real.exp (-(a + b) * ‖x - gc a b A B‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have := gauss_exponent ha hb A B x
  unfold gc; linarith

lemma norm_gc_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : R3) :
    ‖gc a b A B - A‖ ≤ ‖A - B‖ := by
  have hab : 0 < a + b := by linarith
  have : gc a b A B - A = (b / (a + b)) • (B - A) := by
    unfold gc
    calc (a + b)⁻¹ • (a • A + b • B) - A
        = (a + b)⁻¹ • (a • A + b • B) - (a + b)⁻¹ • ((a + b) • A) := by
          rw [smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
      _ = (a + b)⁻¹ • (a • A + b • B - (a + b) • A) := (smul_sub _ _ _).symm
      _ = (a + b)⁻¹ • (b • (B - A)) := by congr 1; module
      _ = (b / (a + b)) • (B - A) := by rw [smul_smul, div_eq_inv_mul]
  rw [this, norm_smul, norm_sub_rev B A, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hab).2 (by linarith))

theorem coul1_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : R3) :
    Integrable (fun x : R3 => Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) / ‖x - C‖) ∧
    0 ≤ ∫ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) / ‖x - C‖ ∧
    ∫ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) / ‖x - C‖
      ≤ Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) * Kc' (a + b) ∧
    (0 < ‖gc a b A B - C‖ → ∫ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) / ‖x - C‖
      ≤ Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) * (Kc (a + b) / ‖gc a b A B - C‖)) := by
  have hab : 0 < a + b := by linarith
  have e : ∀ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) / ‖x - C‖ =
      Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) *
        (Real.exp (-(a + b) * ‖x - gc a b A B‖ ^ 2) / ‖x - C‖) := by
    intro x; rw [gauss_mul_eq ha hb, mul_div_assoc]
  simp_rw [e]
  refine ⟨(integrable_gauss_coulomb hab _ C).const_mul _, ?_, ?_, ?_⟩
  · exact integral_nonneg fun x => by positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_gauss_coulomb_le hab _ C) (Real.exp_pos _).le
  · intro h
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_gauss_coulomb_le_far hab h) (Real.exp_pos _).le


theorem coul2_prod {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (A B C D : R3) :
    Integrable (fun z : R3 × R3 =>
      Real.exp (-a * ‖z.1 - A‖ ^ 2) * Real.exp (-b * ‖z.1 - B‖ ^ 2) *
        (Real.exp (-c * ‖z.2 - C‖ ^ 2) * Real.exp (-d * ‖z.2 - D‖ ^ 2)) / ‖z.1 - z.2‖)
      (volume : Measure (R3 × R3)) ∧
    0 ≤ ∫ x : R3, ∫ y : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) *
        (Real.exp (-c * ‖y - C‖ ^ 2) * Real.exp (-d * ‖y - D‖ ^ 2)) / ‖x - y‖ ∧
    ∫ x : R3, ∫ y : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) *
        (Real.exp (-c * ‖y - C‖ ^ 2) * Real.exp (-d * ‖y - D‖ ^ 2)) / ‖x - y‖
      ≤ Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) * Real.exp (-(c * d / (c + d)) * ‖C - D‖ ^ 2) *
        ((π / (a + b)) ^ (3 / 2 : ℝ) * Kc' (c + d)) ∧
    (0 < ‖gc a b A B - gc c d C D‖ →
      ∫ x : R3, ∫ y : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) *
        (Real.exp (-c * ‖y - C‖ ^ 2) * Real.exp (-d * ‖y - D‖ ^ 2)) / ‖x - y‖
      ≤ Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) * Real.exp (-(c * d / (c + d)) * ‖C - D‖ ^ 2) *
        (Kc (c + d) * Kc (a + b) / ‖gc a b A B - gc c d C D‖)) := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  set E1 := Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2)
  set E2 := Real.exp (-(c * d / (c + d)) * ‖C - D‖ ^ 2)
  have e : ∀ x y : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) *
        (Real.exp (-c * ‖y - C‖ ^ 2) * Real.exp (-d * ‖y - D‖ ^ 2)) / ‖x - y‖ =
      (E1 * E2) * (Real.exp (-(a + b) * ‖x - gc a b A B‖ ^ 2) *
        Real.exp (-(c + d) * ‖y - gc c d C D‖ ^ 2) / ‖x - y‖) := by
    intro x y
    rw [gauss_mul_eq ha hb, gauss_mul_eq hc hd]; ring
  have hE : 0 ≤ E1 * E2 := by positivity
  have hI := integrable_gauss_coulomb2 hab hcd (gc a b A B) (gc c d C D)
  obtain ⟨h0, h1⟩ := integral_gauss_coulomb2_le hab hcd (gc a b A B) (gc c d C D)
  simp_rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hI.const_mul (E1 * E2)
  · simp_rw [integral_const_mul]; exact mul_nonneg hE h0
  · simp_rw [integral_const_mul]
    calc _ ≤ (E1 * E2) * ((π / (a + b)) ^ (3 / 2 : ℝ) * Kc' (c + d)) :=
          mul_le_mul_of_nonneg_left h1 hE
      _ = _ := rfl
  · intro h
    simp_rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_gauss_coulomb2_le_far hab hcd h) hE

/-! ### contracted Gaussians (`sfun`) -/

lemma exists_rate (B : SBasis) : ∃ κ : ℝ, 0 < κ ∧ ∀ k l : Fin B.n,
    κ ≤ B.α k * B.α l / (B.α k + B.α l) := by
  have hpos : ∀ k l : Fin B.n, 0 < B.α k * B.α l / (B.α k + B.α l) := fun k l => by
    have := B.α_pos k; have := B.α_pos l; positivity
  by_cases h : Nonempty (Fin B.n × Fin B.n)
  · obtain ⟨⟨k0, l0⟩, hm⟩ := Finite.exists_min (fun kl : Fin B.n × Fin B.n =>
      B.α kl.1 * B.α kl.2 / (B.α kl.1 + B.α kl.2))
    exact ⟨_, hpos k0 l0, fun k l => hm (k, l)⟩
  · exact ⟨1, one_pos, fun k l => (h ⟨(k, l)⟩).elim⟩

theorem sfun_div_eq (B : SBasis) (A A' C x : R3) :
    sfun B A x * sfun B A' x / ‖x - C‖ = ∑ k, ∑ l, B.c k * B.c l *
      (Real.exp (-(B.α k) * ‖x - A‖ ^ 2) * Real.exp (-(B.α l) * ‖x - A'‖ ^ 2) / ‖x - C‖) := by
  rw [sfun_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem integrable_sfun_coulomb (B : SBasis) (A A' C : R3) :
    Integrable (fun x : R3 => sfun B A x * sfun B A' x / ‖x - C‖) := by
  simp_rw [sfun_div_eq]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact (coul1_prod (B.α_pos k) (B.α_pos l) A A' C).1.const_mul _

theorem integral_sfun_coulomb_eq (B : SBasis) (A A' C : R3) :
    ∫ x : R3, sfun B A x * sfun B A' x / ‖x - C‖ = ∑ k, ∑ l, B.c k * B.c l *
      ∫ x : R3, Real.exp (-(B.α k) * ‖x - A‖ ^ 2) * Real.exp (-(B.α l) * ‖x - A'‖ ^ 2) / ‖x - C‖ := by
  simp_rw [sfun_div_eq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (coul1_prod (B.α_pos k) (B.α_pos l) A A' C).1.const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (coul1_prod (B.α_pos k) (B.α_pos l) A A' C).1.const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

/-- **exponential smallness / uniform bound** for the Coulomb integral of a pair of contracted
Gaussians against a point charge -/
theorem sfun_coulomb_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ A A' C : R3,
      |∫ x : R3, sfun B A x * sfun B A' x / ‖x - C‖| ≤ K * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
  obtain ⟨κ, hκ, hk⟩ := exists_rate B
  refine ⟨∑ k, ∑ l, |B.c k * B.c l| * Kc' (B.α k + B.α l), κ, ?_, hκ, fun A A' C => ?_⟩
  · refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _)
      (Kc'_nonneg (by have := B.α_pos k; have := B.α_pos l; linarith))
  rw [integral_sfun_coulomb_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have ak := B.α_pos k; have al := B.α_pos l
  obtain ⟨_, h0, h1, _⟩ := coul1_prod ak al A A' C
  rw [abs_mul, abs_of_nonneg h0]
  have hexp : Real.exp (-(B.α k * B.α l / (B.α k + B.α l)) * ‖A - A'‖ ^ 2) ≤
      Real.exp (-κ * ‖A - A'‖ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [hk k l, sq_nonneg ‖A - A'‖])
  calc |B.c k * B.c l| * _ ≤ |B.c k * B.c l| * (Real.exp (-(B.α k * B.α l / (B.α k + B.α l)) * ‖A - A'‖ ^ 2) *
          Kc' (B.α k + B.α l)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |B.c k * B.c l| * (Real.exp (-κ * ‖A - A'‖ ^ 2) * Kc' (B.α k + B.α l)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right hexp (Kc'_nonneg (by linarith))
    _ = _ := by ring

/-- **`O(1/R)` decay** of the Coulomb integral of a pair of nearby contracted Gaussians against
a point charge at distance `‖A - C‖ ≥ 2‖A - A'‖` -/
theorem sfun_coulomb_far (B : SBasis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A A' C : R3, 0 < ‖A - C‖ → 2 * ‖A - A'‖ ≤ ‖A - C‖ →
      |∫ x : R3, sfun B A x * sfun B A' x / ‖x - C‖| ≤ K / ‖A - C‖ := by
  refine ⟨∑ k, ∑ l, |B.c k * B.c l| * (2 * Kc (B.α k + B.α l)), ?_, fun A A' C hAC hL => ?_⟩
  · refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg (by norm_num) (Kc_nonneg (by have := B.α_pos k; have := B.α_pos l; linarith)))
  rw [integral_sfun_coulomb_eq, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have ak := B.α_pos k; have al := B.α_pos l
  have hP : ‖A - C‖ / 2 ≤ ‖gc (B.α k) (B.α l) A A' - C‖ := by
    have h1 := norm_gc_sub_le ak al A A'
    have h2 : ‖A - C‖ ≤ ‖gc (B.α k) (B.α l) A A' - A‖ + ‖gc (B.α k) (B.α l) A A' - C‖ := by
      calc ‖A - C‖ = ‖(gc (B.α k) (B.α l) A A' - C) - (gc (B.α k) (B.α l) A A' - A)‖ := by
            congr 1; abel
        _ ≤ ‖gc (B.α k) (B.α l) A A' - C‖ + ‖gc (B.α k) (B.α l) A A' - A‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  have hPpos : 0 < ‖gc (B.α k) (B.α l) A A' - C‖ := lt_of_lt_of_le (by positivity) hP
  obtain ⟨_, h0, _, h2⟩ := coul1_prod ak al A A' C
  have h2 := h2 hPpos
  rw [abs_mul, abs_of_nonneg h0]
  have hE : Real.exp (-(B.α k * B.α l / (B.α k + B.α l)) * ‖A - A'‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < B.α k * B.α l / (B.α k + B.α l) := by positivity
    nlinarith [sq_nonneg ‖A - A'‖]
  have hKc := Kc_nonneg (p := B.α k + B.α l) (by linarith)
  have hq : Kc (B.α k + B.α l) / ‖gc (B.α k) (B.α l) A A' - C‖ ≤ 2 * Kc (B.α k + B.α l) / ‖A - C‖ := by
    rw [div_le_div_iff₀ hPpos hAC]; nlinarith
  calc |B.c k * B.c l| * _ ≤ |B.c k * B.c l| * (1 * (Kc (B.α k + B.α l) /
          ‖gc (B.α k) (B.α l) A A' - C‖)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine h2.trans ?_
        exact mul_le_mul_of_nonneg_right hE (by positivity)
    _ ≤ |B.c k * B.c l| * (2 * Kc (B.α k + B.α l) / ‖A - C‖) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = _ := by ring


/-! ### two-electron integrals of contracted Gaussians -/

lemma sfun_mul' (B : SBasis) (A A' x : R3) :
    sfun B A x * sfun B A' x = ∑ p : Fin B.n × Fin B.n, (B.c p.1 * B.c p.2) *
      (Real.exp (-(B.α p.1) * ‖x - A‖ ^ 2) * Real.exp (-(B.α p.2) * ‖x - A'‖ ^ 2)) := by
  rw [sfun_mul, ← Finset.sum_product']; rfl

/-- the `(p,q)` Gaussian-pair term of the two-electron integrand -/
noncomputable def tt (B : SBasis) (A A' C C' : R3) (p q : Fin B.n × Fin B.n) (x y : R3) : ℝ :=
  Real.exp (-(B.α p.1) * ‖x - A‖ ^ 2) * Real.exp (-(B.α p.2) * ‖x - A'‖ ^ 2) *
    (Real.exp (-(B.α q.1) * ‖y - C‖ ^ 2) * Real.exp (-(B.α q.2) * ‖y - C'‖ ^ 2)) / ‖x - y‖

lemma sfun2_eq (B : SBasis) (A A' C C' x y : R3) :
    sfun B A x * sfun B A' x * sfun B C y * sfun B C' y / ‖x - y‖ =
      ∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n,
        (B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)) * tt B A A' C C' p q x y := by
  have : sfun B A x * sfun B A' x * sfun B C y * sfun B C' y =
      (sfun B A x * sfun B A' x) * (sfun B C y * sfun B C' y) := by ring
  rw [this, sfun_mul', sfun_mul', Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold tt; ring

theorem integrable_sfun2 (B : SBasis) (A A' C C' : R3) :
    Integrable (fun z : R3 × R3 =>
      sfun B A z.1 * sfun B A' z.1 * sfun B C z.2 * sfun B C' z.2 / ‖z.1 - z.2‖)
      (volume : Measure (R3 × R3)) := by
  simp_rw [sfun2_eq]
  refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
  exact (coul2_prod (B.α_pos p.1) (B.α_pos p.2) (B.α_pos q.1) (B.α_pos q.2) A A' C C').1.const_mul _

theorem integral_sfun2_eq (B : SBasis) (A A' C C' : R3) :
    ∫ x : R3, ∫ y : R3, sfun B A x * sfun B A' x * sfun B C y * sfun B C' y / ‖x - y‖ =
      ∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n,
        (B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)) *
          ∫ x : R3, ∫ y : R3, tt B A A' C C' p q x y := by
  have hI : ∀ p q : Fin B.n × Fin B.n, Integrable (fun z : R3 × R3 => tt B A A' C C' p q z.1 z.2)
      (volume : Measure (R3 × R3)) := fun p q =>
    (coul2_prod (B.α_pos p.1) (B.α_pos p.2) (B.α_pos q.1) (B.α_pos q.2) A A' C C').1
  -- slice integrability for every x
  have hS : ∀ (p q : Fin B.n × Fin B.n) (x : R3), Integrable (fun y : R3 => tt B A A' C C' p q x y) := by
    intro p q x
    have := (coul1_prod (B.α_pos q.1) (B.α_pos q.2) C C' x).1.const_mul
      (Real.exp (-(B.α p.1) * ‖x - A‖ ^ 2) * Real.exp (-(B.α p.2) * ‖x - A'‖ ^ 2))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [tt, norm_sub_rev y x]; ring
  have hX : ∀ p q : Fin B.n × Fin B.n, Integrable (fun x : R3 => ∫ y : R3, tt B A A' C C' p q x y) :=
    fun p q => (hI p q).integral_prod_left
  simp_rw [sfun2_eq]
  have step1 : ∀ x : R3, ∫ y : R3, ∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n,
      (B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)) * tt B A A' C C' p q x y =
      ∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n,
      (B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)) * ∫ y : R3, tt B A A' C C' p q x y := by
    intro x
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hS p q x).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => (hS p q x).const_mul _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]
  simp_rw [step1]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hX p q).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hX p q).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]


/-- **exponential smallness / uniform bound** for the two-electron integral of contracted-Gaussian
pairs -/
theorem sfun2_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ A A' C C' : R3,
      |∫ x : R3, ∫ y : R3, sfun B A x * sfun B A' x * sfun B C y * sfun B C' y / ‖x - y‖| ≤
        K * Real.exp (-κ * ‖A - A'‖ ^ 2) * Real.exp (-κ * ‖C - C'‖ ^ 2) := by
  obtain ⟨κ, hκ, hk⟩ := exists_rate B
  have hs : ∀ p : Fin B.n × Fin B.n, 0 < B.α p.1 + B.α p.2 := fun p => by
    have := B.α_pos p.1; have := B.α_pos p.2; linarith
  refine ⟨∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n, |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| *
      ((π / (B.α p.1 + B.α p.2)) ^ (3 / 2 : ℝ) * Kc' (B.α q.1 + B.α q.2)), κ, ?_, hκ,
    fun A A' C C' => ?_⟩
  · refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) ?_
    have := Kc'_nonneg (hs q); have := hs p
    positivity
  rw [integral_sfun2_eq, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  obtain ⟨_, h0, h1, _⟩ := coul2_prod (B.α_pos p.1) (B.α_pos p.2) (B.α_pos q.1) (B.α_pos q.2) A A' C C'
  have h0' : 0 ≤ ∫ x : R3, ∫ y : R3, tt B A A' C C' p q x y := h0
  have h1' : ∫ x : R3, ∫ y : R3, tt B A A' C C' p q x y ≤
      Real.exp (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2) *
      Real.exp (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2) *
        ((π / (B.α p.1 + B.α p.2)) ^ (3 / 2 : ℝ) * Kc' (B.α q.1 + B.α q.2)) := h1
  rw [abs_mul, abs_of_nonneg h0']
  have e1 : Real.exp (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2) ≤
      Real.exp (-κ * ‖A - A'‖ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [hk p.1 p.2, sq_nonneg ‖A - A'‖])
  have e2 : Real.exp (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2) ≤
      Real.exp (-κ * ‖C - C'‖ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [hk q.1 q.2, sq_nonneg ‖C - C'‖])
  have hG : 0 ≤ (π / (B.α p.1 + B.α p.2)) ^ (3 / 2 : ℝ) * Kc' (B.α q.1 + B.α q.2) := by
    have := Kc'_nonneg (hs q); have := hs p; positivity
  calc |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| * _
      ≤ |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| *
        (Real.exp (-κ * ‖A - A'‖ ^ 2) * Real.exp (-κ * ‖C - C'‖ ^ 2) *
          ((π / (B.α p.1 + B.α p.2)) ^ (3 / 2 : ℝ) * Kc' (B.α q.1 + B.α q.2))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine h1'.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le) hG
    _ = _ := by ring

/-- **`O(1/R)` decay** of the two-electron integral between two nearby contracted-Gaussian pairs
centred near `A` and near `C`, when `‖A - C‖ ≥ 2(‖A - A'‖ + ‖C - C'‖)` -/
theorem sfun2_far (B : SBasis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A A' C C' : R3, 0 < ‖A - C‖ → 2 * (‖A - A'‖ + ‖C - C'‖) ≤ ‖A - C‖ →
      |∫ x : R3, ∫ y : R3, sfun B A x * sfun B A' x * sfun B C y * sfun B C' y / ‖x - y‖| ≤
        K / ‖A - C‖ := by
  have hs : ∀ p : Fin B.n × Fin B.n, 0 < B.α p.1 + B.α p.2 := fun p => by
    have := B.α_pos p.1; have := B.α_pos p.2; linarith
  refine ⟨∑ p : Fin B.n × Fin B.n, ∑ q : Fin B.n × Fin B.n, |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| *
      (2 * (Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2))), ?_, fun A A' C C' hAC hL => ?_⟩
  · refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) ?_
    have := Kc_nonneg (hs q); have := Kc_nonneg (hs p)
    positivity
  rw [integral_sfun2_eq, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have ap := B.α_pos p.1; have ap2 := B.α_pos p.2
  have aq := B.α_pos q.1; have aq2 := B.α_pos q.2
  set P := gc (B.α p.1) (B.α p.2) A A' with hPdef
  set Q := gc (B.α q.1) (B.α q.2) C C' with hQdef
  have hP : ‖A - C‖ / 2 ≤ ‖P - Q‖ := by
    have h1 := norm_gc_sub_le ap ap2 A A'
    have h2 := norm_gc_sub_le aq aq2 C C'
    have h3 : ‖A - C‖ ≤ ‖P - A‖ + ‖P - Q‖ + ‖Q - C‖ := by
      calc ‖A - C‖ = ‖(P - Q) - (P - A) + (Q - C)‖ := by congr 1; abel
        _ ≤ ‖(P - Q) - (P - A)‖ + ‖Q - C‖ := norm_add_le _ _
        _ ≤ ‖P - Q‖ + ‖P - A‖ + ‖Q - C‖ := by
            have := norm_sub_le (P - Q) (P - A); linarith
        _ = _ := by ring
    linarith
  have hPpos : 0 < ‖P - Q‖ := lt_of_lt_of_le (by positivity) hP
  obtain ⟨_, h0, _, h2⟩ := coul2_prod (B.α_pos p.1) (B.α_pos p.2) (B.α_pos q.1) (B.α_pos q.2) A A' C C'
  have h0' : 0 ≤ ∫ x : R3, ∫ y : R3, tt B A A' C C' p q x y := h0
  have h2' := h2 hPpos
  have h2'' : ∫ x : R3, ∫ y : R3, tt B A A' C C' p q x y ≤
      Real.exp (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2) *
      Real.exp (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2) *
        (Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2) / ‖P - Q‖) := h2'
  rw [abs_mul, abs_of_nonneg h0']
  have hE1 : Real.exp (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2) := by positivity
    nlinarith [sq_nonneg ‖A - A'‖]
  have hE2 : Real.exp (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2) := by positivity
    nlinarith [sq_nonneg ‖C - C'‖]
  have hKK : 0 ≤ Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2) :=
    mul_nonneg (Kc_nonneg (hs q)) (Kc_nonneg (hs p))
  have hq : Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2) / ‖P - Q‖ ≤
      2 * (Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2)) / ‖A - C‖ := by
    rw [div_le_div_iff₀ hPpos hAC]; nlinarith
  have hE : Real.exp (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2) *
      Real.exp (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2) ≤ 1 := by
    have := Real.exp_pos (-(B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2)) * ‖A - A'‖ ^ 2)
    have := Real.exp_pos (-(B.α q.1 * B.α q.2 / (B.α q.1 + B.α q.2)) * ‖C - C'‖ ^ 2)
    nlinarith
  calc |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| * _
      ≤ |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| *
        (1 * (Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2) / ‖P - Q‖)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine h2''.trans ?_
        exact mul_le_mul_of_nonneg_right hE (by positivity)
    _ ≤ |B.c p.1 * B.c p.2 * (B.c q.1 * B.c q.2)| *
        (2 * (Kc (B.α q.1 + B.α q.2) * Kc (B.α p.1 + B.α p.2)) / ‖A - C‖) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = _ := by ring


/-! ### normalized orbitals `chi` -/

/-- squared normalization constant of `chi` -/
noncomputable def chiN (B : SBasis) : ℝ := ∫ x, sfun B 0 x ^ 2

lemma chiN_nonneg (B : SBasis) : 0 ≤ chiN B := integral_nonneg fun _ => sq_nonneg _

lemma chi_mul_chi (B : SBasis) (A A' x : R3) :
    chi B A x * chi B A' x = sfun B A x * sfun B A' x / chiN B := by
  unfold chi chiN
  rw [div_mul_div_comm, Real.mul_self_sqrt (integral_nonneg fun y => sq_nonneg _)]

lemma chi2_eq (B : SBasis) (A A' C C' x y : R3) :
    chi B A x * chi B A' x * chi B C y * chi B C' y / ‖x - y‖ =
      (sfun B A x * sfun B A' x * sfun B C y * sfun B C' y / ‖x - y‖) / (chiN B * chiN B) := by
  have : chi B A x * chi B A' x * chi B C y * chi B C' y =
      (chi B A x * chi B A' x) * (chi B C y * chi B C' y) := by ring
  rw [this, chi_mul_chi, chi_mul_chi]
  field_simp

lemma chi1_eq (B : SBasis) (A A' C x : R3) :
    chi B A x * chi B A' x / ‖x - C‖ = (sfun B A x * sfun B A' x / ‖x - C‖) / chiN B := by
  rw [chi_mul_chi]; ring

theorem integrable_chi_coulomb (B : SBasis) (A A' C : R3) :
    Integrable (fun x : R3 => chi B A x * chi B A' x / ‖x - C‖) := by
  simp_rw [chi1_eq]; exact (integrable_sfun_coulomb B A A' C).div_const _

theorem integrable_chi2 (B : SBasis) (A A' C C' : R3) :
    Integrable (fun z : R3 × R3 =>
      chi B A z.1 * chi B A' z.1 * chi B C z.2 * chi B C' z.2 / ‖z.1 - z.2‖)
      (volume : Measure (R3 × R3)) := by
  simp_rw [chi2_eq]; exact (integrable_sfun2 B A A' C C').div_const _

theorem chi_coulomb_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ A A' C : R3,
      |∫ x : R3, chi B A x * chi B A' x / ‖x - C‖| ≤ K * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
  obtain ⟨K, κ, hK, hκ, h⟩ := sfun_coulomb_bound B
  have hN := chiN_nonneg B
  refine ⟨K / chiN B, κ, div_nonneg hK hN, hκ, fun A A' C => ?_⟩
  simp_rw [chi1_eq]
  rw [integral_div, abs_div, abs_of_nonneg hN, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h A A' C) hN

theorem chi_coulomb_far (B : SBasis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A A' C : R3, 0 < ‖A - C‖ → 2 * ‖A - A'‖ ≤ ‖A - C‖ →
      |∫ x : R3, chi B A x * chi B A' x / ‖x - C‖| ≤ K / ‖A - C‖ := by
  obtain ⟨K, hK, h⟩ := sfun_coulomb_far B
  have hN := chiN_nonneg B
  refine ⟨K / chiN B, div_nonneg hK hN, fun A A' C h1 h2 => ?_⟩
  simp_rw [chi1_eq]
  rw [integral_div, abs_div, abs_of_nonneg hN]
  exact (div_le_div_of_nonneg_right (h A A' C h1 h2) hN).trans_eq (div_right_comm _ _ _)

theorem chi2_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ A A' C C' : R3,
      |∫ x : R3, ∫ y : R3, chi B A x * chi B A' x * chi B C y * chi B C' y / ‖x - y‖| ≤
        K * Real.exp (-κ * ‖A - A'‖ ^ 2) * Real.exp (-κ * ‖C - C'‖ ^ 2) := by
  obtain ⟨K, κ, hK, hκ, h⟩ := sfun2_bound B
  have hN := mul_nonneg (chiN_nonneg B) (chiN_nonneg B)
  refine ⟨K / (chiN B * chiN B), κ, div_nonneg hK hN, hκ, fun A A' C C' => ?_⟩
  simp_rw [chi2_eq]
  simp_rw [integral_div]
  rw [abs_div, abs_of_nonneg hN, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h A A' C C') hN

theorem chi2_far (B : SBasis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A A' C C' : R3, 0 < ‖A - C‖ → 2 * (‖A - A'‖ + ‖C - C'‖) ≤ ‖A - C‖ →
      |∫ x : R3, ∫ y : R3, chi B A x * chi B A' x * chi B C y * chi B C' y / ‖x - y‖| ≤
        K / ‖A - C‖ := by
  obtain ⟨K, hK, h⟩ := sfun2_far B
  have hN := mul_nonneg (chiN_nonneg B) (chiN_nonneg B)
  refine ⟨K / (chiN B * chiN B), div_nonneg hK hN, fun A A' C C' h1 h2 => ?_⟩
  simp_rw [chi2_eq]
  simp_rw [integral_div]
  rw [abs_div, abs_of_nonneg hN]
  exact (div_le_div_of_nonneg_right (h A A' C C' h1 h2) hN).trans_eq (div_right_comm _ _ _)

end ASQCI.H2C.Mol
