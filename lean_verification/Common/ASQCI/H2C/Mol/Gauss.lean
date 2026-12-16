import ASQCI.H2C.Mol.Model

/-!
# Gaussian integrals and overlaps

Integrability and closed forms for Gaussians on `R3`, the overlap of contracted s-type Gaussians, non-degeneracy and
normalization of `chi`, strict Cauchy–Schwarz for the intra-molecular overlap, and Gaussian decay of overlaps between
distant centres.
-/
open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real
namespace ASQCI.H2C.Mol

theorem integrable_gauss0 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : R3 => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (b := (b : ℂ))
    (by simpa using hb) 0 0
  have h2 := h.norm
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

theorem integrable_gauss {a : ℝ} (ha : 0 < a) (A : R3) :
    Integrable (fun x : R3 => Real.exp (-a * ‖x - A‖ ^ 2)) :=
  (integrable_gauss0 ha).comp_sub_right A

theorem integral_gauss0 {b : ℝ} (hb : 0 < b) :
    ∫ x : R3, Real.exp (-b * ‖x‖ ^ 2) = (π / b) ^ (3 / 2 : ℝ) := by
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) hb
  simpa [finrank_euclideanSpace] using this

theorem gauss_exponent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B x : R3) :
    a * ‖x - A‖ ^ 2 + b * ‖x - B‖ ^ 2 =
      a * b / (a + b) * ‖A - B‖ ^ 2 + (a + b) * ‖x - (a + b)⁻¹ • (a • A + b • B)‖ ^ 2 := by
  have hab : 0 < a + b := by linarith
  have e1 : x - (a + b)⁻¹ • (a • A + b • B) = (a + b)⁻¹ • (a • (x - A) + b • (x - B)) := by
    have : x = (a + b)⁻¹ • ((a + b) • x) := by rw [smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
    conv_lhs => rw [this]
    rw [← smul_sub]; congr 1; simp only [add_smul, smul_sub]; abel
  have e2 : A - B = (x - B) - (x - A) := by abel
  rw [e1, e2]
  generalize x - A = u
  generalize x - B = v
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hab, abs_of_pos ha, abs_of_pos hb, mul_pow,
    RCLike.conj_to_real, inv_pow]
  rw [real_inner_comm]
  field_simp
  ring

theorem integral_gauss_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : R3) :
    ∫ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) =
      (π / (a + b)) ^ (3 / 2 : ℝ) * Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) := by
  have hab : 0 < a + b := by linarith
  have : ∀ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) =
      Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) *
        Real.exp (-(a + b) * ‖x - (a + b)⁻¹ • (a • A + b • B)‖ ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have := gauss_exponent ha hb A B x; linarith
  simp_rw [this]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : R3 => Real.exp (-(a + b) * ‖x‖ ^ 2)),
    integral_gauss0 hab]
  ring

theorem integrable_gauss_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : R3) :
    Integrable (fun x : R3 => Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2)) := by
  have hab : 0 < a + b := by linarith
  have : ∀ x : R3, Real.exp (-a * ‖x - A‖ ^ 2) * Real.exp (-b * ‖x - B‖ ^ 2) =
      Real.exp (-(a * b / (a + b)) * ‖A - B‖ ^ 2) *
        Real.exp (-(a + b) * ‖x - (a + b)⁻¹ • (a • A + b • B)‖ ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have := gauss_exponent ha hb A B x; linarith
  simp_rw [this]
  exact (integrable_gauss hab _).const_mul _

/-! ### contracted Gaussians -/

theorem sfun_mul (B : SBasis) (A A' x : R3) :
    sfun B A x * sfun B A' x = ∑ k, ∑ l, B.c k * B.c l *
      (Real.exp (-(B.α k) * ‖x - A‖ ^ 2) * Real.exp (-(B.α l) * ‖x - A'‖ ^ 2)) := by
  unfold sfun
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem integrable_sfun_mul (B : SBasis) (A A' : R3) :
    Integrable (fun x => sfun B A x * sfun B A' x) := by
  simp_rw [sfun_mul]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact (integrable_gauss_product (B.α_pos k) (B.α_pos l) A A').const_mul _

/-- the overlap of two (unnormalized) contracted Gaussians, explicitly -/
theorem integral_sfun_mul (B : SBasis) (A A' : R3) :
    ∫ x, sfun B A x * sfun B A' x = ∑ k, ∑ l, B.c k * B.c l *
      ((π / (B.α k + B.α l)) ^ (3 / 2 : ℝ) *
        Real.exp (-(B.α k * B.α l / (B.α k + B.α l)) * ‖A - A'‖ ^ 2)) := by
  simp_rw [sfun_mul]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_gauss_product (B.α_pos k) (B.α_pos l) A A').const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_gauss_product (B.α_pos k) (B.α_pos l) A A').const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_gauss_product (B.α_pos k) (B.α_pos l)]

theorem continuous_sfun (B : SBasis) (A : R3) : Continuous (sfun B A) := by
  unfold sfun; fun_prop

/-- the self-overlap of a contracted Gaussian does not depend on its centre -/
theorem integral_sfun_sq_indep (B : SBasis) (A : R3) :
    ∫ x, sfun B A x ^ 2 = ∫ x, sfun B 0 x ^ 2 := by
  simp_rw [sq, integral_sfun_mul, sub_self]

/-- non-degeneracy: the contraction does not cancel identically (automatic e.g. for distinct exponents) -/
def SBasis.NonDeg (B : SBasis) : Prop := ∃ x : R3, sfun B 0 x ≠ 0

theorem integral_pos_of_continuous {f : R3 → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f x ^ 2))
    {x : R3} (hx : f x ≠ 0) : 0 < ∫ y, f y ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun y => sq_nonneg (f y)) hi]
  have ho : IsOpen (Function.support fun y => f y ^ 2) :=
    (isOpen_ne_fun (hc.pow 2) continuous_const).mono fun y hy => by simpa using hy
  exact ho.measure_pos _ ⟨x, by simpa using hx⟩

theorem integral_sfun_sq_pos {B : SBasis} (h : B.NonDeg) : 0 < ∫ x, sfun B 0 x ^ 2 := by
  obtain ⟨x, hx⟩ := h
  exact integral_pos_of_continuous (continuous_sfun B 0)
    (by simpa [sq] using integrable_sfun_mul B 0 0) hx

theorem integral_chi_mul (B : SBasis) (A A' : R3) :
    ∫ x, chi B A x * chi B A' x = (∫ x, sfun B A x * sfun B A' x) / ∫ x, sfun B 0 x ^ 2 := by
  have : ∀ x, chi B A x * chi B A' x = (sfun B A x * sfun B A' x) / ∫ x, sfun B 0 x ^ 2 := by
    intro x
    unfold chi
    rw [div_mul_div_comm, Real.mul_self_sqrt]
    exact (integral_nonneg fun y => sq_nonneg _)
  simp_rw [this]
  rw [integral_div]

/-- normalization -/
theorem integral_chi_sq {B : SBasis} (h : B.NonDeg) (A : R3) : ∫ x, chi B A x ^ 2 = 1 := by
  have := integral_chi_mul B A A
  simp_rw [sq]
  rw [this]
  simp_rw [← sq]
  rw [integral_sfun_sq_indep]
  exact div_self (integral_sfun_sq_pos h).ne'


/-! ### strict Cauchy–Schwarz for the intra-molecular overlap -/

open Filter Topology in
theorem tendsto_sfun_line (B : SBasis) {v : R3} (hv : v ≠ 0) (x : R3) :
    Tendsto (fun n : ℕ => sfun B 0 (x + (n : ℝ) • v)) atTop (𝓝 0) := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ‖v‖ + (-‖x‖)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hv').atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => ‖x + (n : ℝ) • v‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) h1
    have : ‖(n : ℝ) • v‖ ≤ ‖x + (n : ℝ) • v‖ + ‖x‖ := by
      have := norm_sub_le (x + (n : ℝ) • v) x
      simpa using this
    rw [norm_smul, Real.norm_natCast] at this
    linarith
  have h3 : Tendsto (fun n : ℕ => ‖x + (n : ℝ) • v‖ ^ 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero)).comp h2
  have : Tendsto (fun n : ℕ => ∑ k, B.c k * Real.exp (-(B.α k) * ‖x + (n : ℝ) • v - 0‖ ^ 2)) atTop
      (𝓝 (∑ k : Fin B.n, B.c k * 0)) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
    have h4 : Tendsto (fun n : ℕ => -(B.α k) * ‖x + (n : ℝ) • v - 0‖ ^ 2) atTop atBot := by
      simp only [sub_zero]
      exact h3.const_mul_atTop_of_neg (by linarith [B.α_pos k])
    exact Real.tendsto_exp_atBot.comp h4
  simpa [sfun] using this

theorem sfun_shift (B : SBasis) (v y : R3) : sfun B v y = sfun B 0 (y - v) := by
  simp [sfun]

theorem sfun_ne_pm {B : SBasis} (hB : B.NonDeg) {v : R3} (hv : v ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ x, sfun B 0 x - ε * sfun B v x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hper : ∀ y, |sfun B 0 y| = |sfun B 0 (y - v)| := by
    intro y
    have := hcon y
    rw [sfun_shift B v y] at this
    have h : sfun B 0 y = ε * sfun B 0 (y - v) := by linarith
    rw [h, abs_mul]; rcases hε with rfl | rfl <;> simp
  obtain ⟨x, hx⟩ := hB
  have hn : ∀ n : ℕ, |sfun B 0 (x + (n : ℝ) • v)| = |sfun B 0 x| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, hper (x + ((n + 1 : ℕ) : ℝ) • v)]
      congr 3
      push_cast; rw [add_smul, one_smul]; abel
  have hlim := (tendsto_sfun_line B hv x).abs
  simp only [abs_zero] at hlim
  have : Filter.Tendsto (fun n : ℕ => |sfun B 0 (x + (n : ℝ) • v)|) Filter.atTop (nhds (|sfun B 0 x|)) := by
    simp_rw [hn]; exact tendsto_const_nhds
  exact hx (abs_eq_zero.mp (tendsto_nhds_unique this hlim))

/-- `-N < ∫ s_0 s_v < N` for a nonzero displacement `v` (strict Cauchy–Schwarz) -/
theorem abs_integral_sfun_mul_lt {B : SBasis} (hB : B.NonDeg) {v : R3} (hv : v ≠ 0) :
    |∫ x, sfun B 0 x * sfun B v x| < ∫ x, sfun B 0 x ^ 2 := by
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      0 < 2 * (∫ x, sfun B 0 x ^ 2) - 2 * ε * ∫ x, sfun B 0 x * sfun B v x := by
    intro ε hε
    obtain ⟨x, hx⟩ := sfun_ne_pm hB hv ε hε
    have hc : Continuous fun y => sfun B 0 y - ε * sfun B v y :=
      (continuous_sfun B 0).sub (continuous_const.mul (continuous_sfun B v))
    have hi : Integrable (fun y => (sfun B 0 y - ε * sfun B v y) ^ 2) := by
      have e : ∀ y, (sfun B 0 y - ε * sfun B v y) ^ 2 =
          sfun B 0 y * sfun B 0 y - 2 * ε * (sfun B 0 y * sfun B v y) + ε ^ 2 * (sfun B v y * sfun B v y) := by
        intro y; ring
      simp_rw [e]
      exact ((integrable_sfun_mul B 0 0).sub ((integrable_sfun_mul B 0 v).const_mul _)).add
        ((integrable_sfun_mul B v v).const_mul _)
    have hp := integral_pos_of_continuous hc hi hx
    have e : ∀ y, (sfun B 0 y - ε * sfun B v y) ^ 2 =
        sfun B 0 y * sfun B 0 y - 2 * ε * (sfun B 0 y * sfun B v y) + ε ^ 2 * (sfun B v y * sfun B v y) := by
      intro y; ring
    have hI : ∫ y, (sfun B 0 y - ε * sfun B v y) ^ 2 =
        (∫ x, sfun B 0 x * sfun B 0 x) - 2 * ε * (∫ x, sfun B 0 x * sfun B v x) +
          ε ^ 2 * ∫ x, sfun B v x * sfun B v x := by
      simp_rw [e]
      have i1 := integrable_sfun_mul B 0 0
      have i2 := (integrable_sfun_mul B 0 v).const_mul (2 * ε)
      have i3 := (integrable_sfun_mul B v v).const_mul (ε ^ 2)
      have h := integral_add (i1.sub i2) i3
      have h' := integral_sub i1 i2
      simp only [Pi.sub_apply] at h
      rw [h, h', integral_const_mul, integral_const_mul]
    rw [hI] at hp
    have h2 : ∫ x, sfun B v x * sfun B v x = ∫ x, sfun B 0 x ^ 2 := by
      simpa [sq] using integral_sfun_sq_indep B v
    have h3 : ∫ x, sfun B 0 x * sfun B 0 x = ∫ x, sfun B 0 x ^ 2 := by simp [sq]
    rw [h2, h3] at hp
    rcases hε with rfl | rfl <;> nlinarith
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [abs_lt]; constructor <;> linarith

theorem abs_sIntra_lt_one {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : ds ≠ 0) : |sIntra B ds| < 1 := by
  have hv : axisPt ds ≠ 0 := by
    intro h
    apply hds
    have := congrArg (fun p : R3 => p 0) h
    simpa [axisPt] using this
  unfold sIntra
  rw [integral_chi_mul, abs_div, abs_of_pos (integral_sfun_sq_pos hB), div_lt_one (integral_sfun_sq_pos hB)]
  exact abs_integral_sfun_mul_lt hB hv


/-! ### Gaussian decay of overlaps between distant centres -/

theorem exists_overlap_bound (B : SBasis) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ A A' : R3,
      |∫ x, chi B A x * chi B A' x| ≤ K * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
  obtain ⟨k0, -⟩ := B.c_ne
  have : Nonempty (Fin B.n × Fin B.n) := ⟨(k0, k0)⟩
  set γ : Fin B.n × Fin B.n → ℝ := fun p => B.α p.1 * B.α p.2 / (B.α p.1 + B.α p.2) with hγ
  have hγpos : ∀ p, 0 < γ p := fun p => by
    have := B.α_pos p.1; have := B.α_pos p.2; simp only [hγ]; positivity
  set κ := Finset.univ.inf' Finset.univ_nonempty γ with hκ
  have hκpos : 0 < κ := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ
    rw [hκ, hp]; exact hγpos p
  have hκle : ∀ p, κ ≤ γ p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  set T : ℝ := ∑ k, ∑ l, |B.c k * B.c l| * (π / (B.α k + B.α l)) ^ (3 / 2 : ℝ) with hT
  set N := ∫ x, sfun B 0 x ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have hT0 : 0 ≤ T := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    have := B.α_pos k; have := B.α_pos l; positivity
  refine ⟨max 1 (T / N), κ, lt_of_lt_of_le one_pos (le_max_left _ _), hκpos, fun A A' => ?_⟩
  have hI : |∫ x, sfun B A x * sfun B A' x| ≤ T * Real.exp (-κ * ‖A - A'‖ ^ 2) := by
    rw [integral_sfun_mul, hT, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have hk := B.α_pos k; have hl := B.α_pos l
    rw [abs_mul, abs_mul (a := (π / (B.α k + B.α l)) ^ (3 / 2 : ℝ)),
      abs_of_pos (by positivity : 0 < (π / (B.α k + B.α l)) ^ (3 / 2 : ℝ)),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.exp_le_exp.mpr ?_
    have := hκle (k, l)
    simp only [hγ] at this
    nlinarith [sq_nonneg ‖A - A'‖]
  rw [integral_chi_mul, abs_div, abs_of_nonneg hN0]
  have he := Real.exp_pos (-κ * ‖A - A'‖ ^ 2)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · rw [div_le_iff₀ hpos]
    calc _ ≤ T * Real.exp (-κ * ‖A - A'‖ ^ 2) := hI
      _ = (T / N) * Real.exp (-κ * ‖A - A'‖ ^ 2) * N := by field_simp
      _ ≤ _ := by
        gcongr
        · exact le_max_right _ _

end ASQCI.H2C.Mol
