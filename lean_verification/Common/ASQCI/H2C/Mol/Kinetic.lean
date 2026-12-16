import ASQCI.H2C.Mol.Gauss
open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real
/-!
# Kinetic integrals of Gaussians

Gradients of contracted Gaussians, integrability of the kinetic integrand, exponential smallness of kinetic integrals
between distant centres, and translation invariance of the one-electron integral.
-/
namespace ASQCI.H2C.Mol

theorem hasGradientAt_gauss (a : ℝ) (A x : R3) :
    HasGradientAt (fun y : R3 => Real.exp (-a * ‖y - A‖ ^ 2))
      ((-2 * a * Real.exp (-a * ‖x - A‖ ^ 2)) • (x - A)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : R3 => y - A) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).sub_const A
  have h2 := h1.norm_sq
  have h3 := (h2.const_mul (-a)).exp
  convert h3 using 1
  ext v
  simp [innerSL_apply_apply]
  ring

/-- gradient of an unnormalized contracted Gaussian -/
noncomputable def sgrad (B : SBasis) (A x : R3) : R3 :=
  (∑ k, (-2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2))) • (x - A)

theorem hasGradientAt_sfun (B : SBasis) (A x : R3) : HasGradientAt (sfun B A) (sgrad B A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (sfun B A) _ x := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin B.n)))
    (A := fun k (y : R3) => B.c k * Real.exp (-(B.α k) * ‖y - A‖ ^ 2))
    (fun k _ => ((hasGradientAt_gauss (B.α k) A x).hasFDerivAt.const_mul (B.c k)))
  convert h using 1
  have e : sgrad B A x = ∑ i, B.c i • ((-2 * B.α i * Real.exp (-B.α i * ‖x - A‖ ^ 2)) • (x - A)) := by
    unfold sgrad
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [e, map_sum]
  simp only [map_smul]

theorem gradient_sfun (B : SBasis) (A x : R3) : gradient (sfun B A) x = sgrad B A x :=
  (hasGradientAt_sfun B A x).gradient

theorem hasGradientAt_chi (B : SBasis) (A x : R3) :
    HasGradientAt (chi B A) ((Real.sqrt (∫ y, sfun B 0 y ^ 2))⁻¹ • sgrad B A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (show HasFDerivAt (sfun B A) _ x from (hasGradientAt_sfun B A x).hasFDerivAt).mul_const
    (Real.sqrt (∫ y, sfun B 0 y ^ 2))⁻¹
  have hc : chi B A = fun y => sfun B A y * (Real.sqrt (∫ y, sfun B 0 y ^ 2))⁻¹ := by
    ext y; simp [chi, div_eq_mul_inv]
  rw [hc]
  convert h using 1
  ext v
  simp [mul_comm]

theorem gradient_chi (B : SBasis) (A x : R3) :
    gradient (chi B A) x = (Real.sqrt (∫ y, sfun B 0 y ^ 2))⁻¹ • sgrad B A x :=
  (hasGradientAt_chi B A x).gradient

theorem norm_mul_exp_le {a : ℝ} (ha : 0 < a) (t : ℝ) (_ht : 0 ≤ t) :
    t * Real.exp (-a * t ^ 2) ≤ Real.exp (-(a / 2) * t ^ 2) / Real.sqrt (2 * a) := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hs]
  have h1 : t * Real.sqrt (2 * a) ≤ Real.exp (a / 2 * t ^ 2) := by
    have e1 : (t * Real.sqrt (2 * a)) ^ 2 = 2 * a * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have e2 := Real.add_one_le_exp (a / 2 * t ^ 2)
    nlinarith [sq_nonneg (t * Real.sqrt (2 * a) / 2 - 1)]
  have e3 : Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t * Real.exp (-a * t ^ 2) * Real.sqrt (2 * a)
      = (t * Real.sqrt (2 * a)) * (Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2)) := by
        rw [e3]; ring
    _ ≤ Real.exp (a / 2 * t ^ 2) * (Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2)) := by
        gcongr
    _ = Real.exp (-(a / 2) * t ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : a / 2 * t ^ 2 + -(a / 2) * t ^ 2 = 0 := by ring
        rw [this, Real.exp_zero, one_mul]

theorem norm_sgrad_le (B : SBasis) (A x : R3) :
    ‖sgrad B A x‖ ≤ ∑ k, |B.c k| * Real.sqrt (2 * B.α k) * Real.exp (-(B.α k / 2) * ‖x - A‖ ^ 2) := by
  unfold sgrad
  rw [norm_smul, Real.norm_eq_abs]
  have hterm : ∀ k, |-2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)| * ‖x - A‖ ≤
      |B.c k| * Real.sqrt (2 * B.α k) * Real.exp (-(B.α k / 2) * ‖x - A‖ ^ 2) := by
    intro k
    have hk := B.α_pos k
    have hs : 0 < Real.sqrt (2 * B.α k) := Real.sqrt_pos.mpr (by linarith)
    have h := norm_mul_exp_le hk ‖x - A‖ (norm_nonneg _)
    have e : |-2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)| =
        2 * B.α k * |B.c k| * Real.exp (-(B.α k) * ‖x - A‖ ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [show (-2 : ℝ) = -(2) from rfl, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hk]
    have e2 : 2 * B.α k = Real.sqrt (2 * B.α k) * Real.sqrt (2 * B.α k) :=
      (Real.mul_self_sqrt (by linarith)).symm
    rw [e]
    calc 2 * B.α k * |B.c k| * Real.exp (-(B.α k) * ‖x - A‖ ^ 2) * ‖x - A‖
        = (2 * B.α k * |B.c k|) * (‖x - A‖ * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)) := by ring
      _ ≤ (2 * B.α k * |B.c k|) * (Real.exp (-(B.α k / 2) * ‖x - A‖ ^ 2) / Real.sqrt (2 * B.α k)) := by
          gcongr
      _ = _ := by
          field_simp
          rw [Real.sq_sqrt (by linarith)]; ring
  calc |∑ k, -2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)| * ‖x - A‖
      ≤ (∑ k, |-2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)|) * ‖x - A‖ := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |-2 * B.α k * B.c k * Real.exp (-(B.α k) * ‖x - A‖ ^ 2)| * ‖x - A‖ := by
        rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k

/-- the Gaussian majorant of the kinetic integrand -/
noncomputable def kinMaj (B : SBasis) (A A' x : R3) : ℝ :=
  ∑ k, ∑ l, (|B.c k| * Real.sqrt (2 * B.α k)) * (|B.c l| * Real.sqrt (2 * B.α l)) *
    (Real.exp (-(B.α k / 2) * ‖x - A‖ ^ 2) * Real.exp (-(B.α l / 2) * ‖x - A'‖ ^ 2))

theorem abs_inner_sgrad_le (B : SBasis) (A A' x : R3) :
    |⟪sgrad B A x, sgrad B A' x⟫| ≤ kinMaj B A A' x := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul (norm_sgrad_le B A x) (norm_sgrad_le B A' x) (norm_nonneg _)
    (Finset.sum_nonneg fun k _ => by positivity)).trans (le_of_eq ?_)
  rw [kinMaj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem integrable_kinMaj (B : SBasis) (A A' : R3) : Integrable (kinMaj B A A') := by
  unfold kinMaj
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact (integrable_gauss_product (by have := B.α_pos k; linarith) (by have := B.α_pos l; linarith) A A').const_mul _

theorem integral_kinMaj (B : SBasis) (A A' : R3) :
    ∫ x, kinMaj B A A' x = ∑ k, ∑ l, (|B.c k| * Real.sqrt (2 * B.α k)) * (|B.c l| * Real.sqrt (2 * B.α l)) *
      ((π / (B.α k / 2 + B.α l / 2)) ^ (3 / 2 : ℝ) *
        Real.exp (-((B.α k / 2) * (B.α l / 2) / (B.α k / 2 + B.α l / 2)) * ‖A - A'‖ ^ 2)) := by
  have hk : ∀ k, 0 < B.α k / 2 := fun k => by have := B.α_pos k; linarith
  unfold kinMaj
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_gauss_product (hk k) (hk l) A A').const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_gauss_product (hk k) (hk l) A A').const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_gauss_product (hk k) (hk l)]

theorem continuous_sgrad (B : SBasis) (A : R3) : Continuous (sgrad B A) := by
  unfold sgrad; fun_prop

theorem integrable_kin_sgrad (B : SBasis) (A A' : R3) :
    Integrable (fun x => ⟪sgrad B A x, sgrad B A' x⟫) := by
  refine (integrable_kinMaj B A A').mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_sgrad B A).inner (continuous_sgrad B A')).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using abs_inner_sgrad_le B A A' x

theorem exists_kin_bound_sgrad (B : SBasis) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ A A' : R3,
      |∫ x, ⟪sgrad B A x, sgrad B A' x⟫| ≤ K * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
  obtain ⟨k0, -⟩ := B.c_ne
  have : Nonempty (Fin B.n × Fin B.n) := ⟨(k0, k0)⟩
  set γ : Fin B.n × Fin B.n → ℝ := fun p =>
    (B.α p.1 / 2) * (B.α p.2 / 2) / (B.α p.1 / 2 + B.α p.2 / 2) with hγ
  have hγpos : ∀ p, 0 < γ p := fun p => by
    have := B.α_pos p.1; have := B.α_pos p.2; simp only [hγ]; positivity
  set κ := Finset.univ.inf' Finset.univ_nonempty γ with hκ
  have hκpos : 0 < κ := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ
    rw [hκ, hp]; exact hγpos p
  have hκle : ∀ p, κ ≤ γ p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  set T : ℝ := ∑ k, ∑ l, (|B.c k| * Real.sqrt (2 * B.α k)) * (|B.c l| * Real.sqrt (2 * B.α l)) *
      (π / (B.α k / 2 + B.α l / 2)) ^ (3 / 2 : ℝ) with hT
  have hT0 : 0 ≤ T := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    have := B.α_pos k; have := B.α_pos l; positivity
  refine ⟨T + 1, κ, by linarith, hκpos, fun A A' => ?_⟩
  have hI : |∫ x, ⟪sgrad B A x, sgrad B A' x⟫| ≤ T * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
    calc |∫ x, ⟪sgrad B A x, sgrad B A' x⟫| = ‖∫ x, ⟪sgrad B A x, sgrad B A' x⟫‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, kinMaj B A A' x := by
          refine norm_integral_le_of_norm_le (integrable_kinMaj B A A') (Filter.Eventually.of_forall fun x => ?_)
          simpa [Real.norm_eq_abs] using abs_inner_sgrad_le B A A' x
      _ ≤ _ := by
          rw [integral_kinMaj, hT, Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ => ?_
          have hk := B.α_pos k; have hl := B.α_pos l
          have := hκle (k, l)
          simp only [hγ] at this
          have hex : Real.exp (-((B.α k / 2) * (B.α l / 2) / (B.α k / 2 + B.α l / 2)) * ‖A - A'‖ ^ 2) ≤
              Real.exp (-κ * ‖A - A'‖ ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖A - A'‖])
          have hP : 0 ≤ (π / (B.α k / 2 + B.α l / 2)) ^ (3 / 2 : ℝ) := by positivity
          have hw : 0 ≤ (|B.c k| * Real.sqrt (2 * B.α k)) * (|B.c l| * Real.sqrt (2 * B.α l)) := by positivity
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex hP) hw
          calc _ ≤ _ := this
            _ = _ := by ring
  have he := Real.exp_pos (-κ * ‖A - A'‖ ^ 2)
  nlinarith

theorem integrable_kin_chi (B : SBasis) (A A' : R3) :
    Integrable (fun x => ⟪gradient (chi B A) x, gradient (chi B A') x⟫) := by
  simp_rw [gradient_chi, inner_smul_left, inner_smul_right]
  exact ((integrable_kin_sgrad B A A').const_mul _).const_mul _

/-- kinetic integrals between two normalized Gaussians are exponentially small in the distance of the centres -/
theorem exists_kin_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ A A' : R3,
      |∫ x, ⟪gradient (chi B A) x, gradient (chi B A') x⟫| ≤ K * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
  obtain ⟨K, κ, hK, hκ, h⟩ := exists_kin_bound_sgrad B
  set s := (Real.sqrt (∫ y, sfun B 0 y ^ 2))⁻¹
  refine ⟨K * s ^ 2 + 1, κ, by positivity, hκ, fun A A' => ?_⟩
  have e : ∫ x, ⟪gradient (chi B A) x, gradient (chi B A') x⟫ =
      s * (s * ∫ x, ⟪sgrad B A x, sgrad B A' x⟫) := by
    simp_rw [gradient_chi, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, integral_const_mul, s]
  rw [e, abs_mul, abs_mul]
  have he := Real.exp_pos (-κ * ‖A - A'‖ ^ 2)
  have := h A A'
  have hs : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
  calc |s| * (|s| * |∫ x, ⟪sgrad B A x, sgrad B A' x⟫|)
      ≤ |s| * (|s| * (K * Real.exp (-κ * ‖A - A'‖ ^ 2))) := by gcongr
    _ = K * s ^ 2 * Real.exp (-κ * ‖A - A'‖ ^ 2) := by rw [← hs]; ring
    _ ≤ _ := by nlinarith [sq_nonneg s]

/-! ### translation invariance -/

theorem gradient_comp_sub (f : R3 → ℝ) (v x : R3) :
    gradient (fun y => f (y - v)) x = gradient f (x - v) := by
  simp [gradient, fderiv_comp_sub]

theorem integral_kin_translate (f g : R3 → ℝ) (v : R3) :
    ∫ x, ⟪gradient (fun y => f (y - v)) x, gradient (fun y => g (y - v)) x⟫ =
      ∫ x, ⟪gradient f x, gradient g x⟫ := by
  simp_rw [gradient_comp_sub]
  exact integral_sub_right_eq_self (fun x => ⟪gradient f x, gradient g x⟫) v

theorem oneE_translate (nuc : Finset R3) (f g : R3 → ℝ) (v : R3) :
    oneE (nuc.image (· + v)) (fun y => f (y - v)) (fun y => g (y - v)) = oneE nuc f g := by
  unfold oneE
  rw [integral_kin_translate, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have := integral_sub_right_eq_self (μ := (volume : Measure R3)) (fun x : R3 => f x * g x / ‖x - N‖) v
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [show x - (N + v) = x - v - N by abel]

theorem twoE_translate (f g h k : R3 → ℝ) (v : R3) :
    twoE (fun y => f (y - v)) (fun y => g (y - v)) (fun y => h (y - v)) (fun y => k (y - v)) =
      twoE f g h k := by
  unfold twoE
  have e : ∀ x y : R3, ‖(x - v) - (y - v)‖ = ‖x - y‖ := fun x y => by congr 1; abel
  have : ∀ x : R3, ∫ y : R3, f (x - v) * g (x - v) * h (y - v) * k (y - v) / ‖x - y‖ =
      ∫ y : R3, f (x - v) * g (x - v) * h y * k y / ‖(x - v) - y‖ := by
    intro x
    rw [← integral_sub_right_eq_self (μ := (volume : Measure R3))
      (fun y : R3 => f (x - v) * g (x - v) * h y * k y / ‖(x - v) - y‖) v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [e]
  simp_rw [this]
  exact integral_sub_right_eq_self (μ := (volume : Measure R3))
    (fun x : R3 => ∫ y : R3, f x * g x * h y * k y / ‖x - y‖) v


theorem chi_translate (B : SBasis) (A v y : R3) : chi B (A + v) y = chi B A (y - v) := by
  unfold chi sfun
  simp_rw [show y - (A + v) = y - v - A by abel]

theorem chi_translate_fun (B : SBasis) (A v : R3) : chi B (A + v) = fun y => chi B A (y - v) :=
  funext fun y => chi_translate B A v y

end ASQCI.H2C.Mol
