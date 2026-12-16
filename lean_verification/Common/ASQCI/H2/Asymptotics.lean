import Mathlib

/-!
# H₂ chain: asymptotics of the shot budget

With `u m = 2^{-(m-1)}` and `A c x = -log(1 - c x)`, the log no-hit rates `a_1, a_0, b_1, b_0`
(`a1`, `a0`, `b1`, `b0` for seed fraction `s` and antibonding probability `q`), the mixing weight `lam`,
the rates `gam`, `bet` and `amax`, and the budget `Ntot w D q s m` of `eqn:h2-sufficient-shot-budget`.
* `tendsto_a1`, `tendsto_a0`, `tendsto_b1`, `tendsto_b0`, `tendsto_lam`: `a_i/u, b_i/u` converge to
  `s, 1-s, q, 1-q`.
* `gam_gt_bet`: for `q < 1/2 < s ≤ 1` and `m ≥ 2`, `γ > β`, so `Ntot` is well defined.
* `tendsto_gap_div_u`, `gap_two_sided`, `gap_isTheta`: `(γ - β)/u → 1/2 - max(1-s, q)`, hence `γ - β = Θ(u)`.
* `ntot_ratio_le_half`: `(m w/(Δ q^m)) e^{a_max - N(γ-β)} ≤ 1/2` at `N = Ntot`.
* `ntot_isBigO`: `Ntot = O(2^m (m + log m))` for fixed `q, s, w_loc, Δ_loc`.
Paper: Appendix `sec:proof-h2-pooling-advantage`, shot budget `eqn:h2-sufficient-shot-budget`.
-/

namespace ASQCI
namespace H2Asymptotics

open Filter Topology

/-- `u = 2^{-(m-1)}` (for `m ≥ 1`). -/
noncomputable def u (m : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ m

/-- `A c x = -log(1 - c x)`; the paper's `a_1,a_0,b_1,b_0` are `A s u, A (1-s) u, A q u, A (1-q) u`. -/
noncomputable def A (c x : ℝ) : ℝ := -Real.log (1 - c * x)

noncomputable def a1 (s : ℝ) (m : ℕ) : ℝ := A s (u m)
noncomputable def a0 (s : ℝ) (m : ℕ) : ℝ := A (1 - s) (u m)
noncomputable def b1 (q : ℝ) (m : ℕ) : ℝ := A q (u m)
noncomputable def b0 (q : ℝ) (m : ℕ) : ℝ := A (1 - q) (u m)
noncomputable def amax (m : ℕ) : ℝ := -Real.log (1 - u m)

noncomputable def lam (q s : ℝ) (m : ℕ) : ℝ :=
  (b0 q m - b1 q m) / (a1 s m - a0 s m + b0 q m - b1 q m)
noncomputable def gam (q s : ℝ) (m : ℕ) : ℝ :=
  lam q s m * a1 s m + (1 - lam q s m) * b1 q m
noncomputable def bet (q s : ℝ) (m : ℕ) : ℝ := max (a0 s m) (b1 q m)

/-- `N_tot` of Eq. (h2-sufficient-shot-budget); `w = w_loc`, `D = Δ_loc`. -/
noncomputable def Ntot (w D q s : ℝ) (m : ℕ) : ℕ :=
  ⌈(Real.log (2 * m * w / (D * q ^ m)) + amax m) / (gam q s m - bet q s m)⌉₊

lemma u_pos (m : ℕ) : 0 < u m := by unfold u; positivity

lemma u_le_half {m : ℕ} (hm : 2 ≤ m) : u m ≤ 1 / 2 := by
  unfold u
  have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  nlinarith

lemma tendsto_u : Tendsto u atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun m => (u_pos m).ne'⟩
  unfold u
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  simpa using this.const_mul 2

lemma tendsto_A_div (c : ℝ) : Tendsto (fun m => A c (u m) / u m) atTop (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ => A c x) c 0 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - c * x) (-c) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).const_sub 1
    have h2 := h1.log (by simp)
    have h3 : HasDerivAt (fun x : ℝ => -Real.log (1 - c * x)) (-(-c / (1 - c * 0))) 0 := h2.fun_neg
    unfold A
    convert h3 using 1
    simp
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).comp tendsto_u
  refine hs.congr fun m => ?_
  simp [Function.comp, slope_def_field, A]

lemma A_strictMono {c c' x : ℝ} (hx : 0 < x) (hcc : c < c') (h1 : c' * x < 1) :
    A c x < A c' x := by
  unfold A
  have h0 : 0 < 1 - c' * x := by linarith
  have : Real.log (1 - c' * x) < Real.log (1 - c * x) :=
    Real.log_lt_log h0 (by nlinarith)
  linarith

lemma A_pos {c x : ℝ} (hx : 0 < x) (hc : 0 < c) (h1 : c * x < 1) : 0 < A c x := by
  unfold A
  have : Real.log (1 - c * x) < 0 := Real.log_neg (by nlinarith) (by nlinarith)
  linarith

variable {q s : ℝ}

lemma b0_gt_b1 (hq : q < 1 / 2) (hq0 : 0 < q) {m : ℕ} (hm : 2 ≤ m) : b1 q m < b0 q m := by
  have := u_le_half hm; have := u_pos m
  exact A_strictMono (u_pos m) (by linarith) (by nlinarith)

lemma a1_gt_a0 (hq : 1 / 2 < s) (hs : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) : a0 s m < a1 s m := by
  have := u_le_half hm; have := u_pos m
  exact A_strictMono (u_pos m) (by linarith) (by nlinarith)

lemma a1_gt_b1 (hqs : q < s) (hq0 : 0 < q) (hs : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) : b1 q m < a1 s m := by
  have := u_le_half hm; have := u_pos m
  exact A_strictMono (u_pos m) hqs (by nlinarith)

lemma b0_gt_a0 (hqs : q < s) (hq0 : 0 < q) (hs : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) : a0 s m < b0 q m := by
  have := u_le_half hm; have := u_pos m
  exact A_strictMono (u_pos m) (by linarith) (by nlinarith)

lemma lam_pos_lt (hq0 : 0 < q) (hq : q < 1 / 2) (hs : 1 / 2 < s) (hs1 : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    0 < lam q s m ∧ lam q s m < 1 := by
  have h1 := b0_gt_b1 hq hq0 hm
  have h2 := a1_gt_a0 hs hs1 hm
  unfold lam
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- the two expressions for γ agree. -/
lemma gam_eq (hq0 : 0 < q) (hq : q < 1 / 2) (hs : 1 / 2 < s) (hs1 : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    gam q s m = lam q s m * a0 s m + (1 - lam q s m) * b0 q m := by
  have h1 := b0_gt_b1 hq hq0 hm
  have h2 := a1_gt_a0 hs hs1 hm
  have hD : a1 s m - a0 s m + b0 q m - b1 q m ≠ 0 := by linarith
  unfold gam lam
  field_simp
  ring

lemma gam_gt_bet (hq0 : 0 < q) (hq : q < 1 / 2) (hs : 1 / 2 < s) (hs1 : s ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    bet q s m < gam q s m := by
  obtain ⟨hl0, hl1⟩ := lam_pos_lt hq0 hq hs hs1 hm
  have e := gam_eq hq0 hq hs hs1 hm
  have c1 := a1_gt_b1 (q := q) (s := s) (by linarith) hq0 hs1 hm
  have c2 := b0_gt_a0 (q := q) (s := s) (by linarith) hq0 hs1 hm
  unfold bet
  apply max_lt
  · rw [e]; nlinarith
  · unfold gam; nlinarith


/-! ### Limits -/

lemma tendsto_a1 (s : ℝ) : Tendsto (fun m => a1 s m / u m) atTop (𝓝 s) := tendsto_A_div s
lemma tendsto_a0 (s : ℝ) : Tendsto (fun m => a0 s m / u m) atTop (𝓝 (1 - s)) := tendsto_A_div (1 - s)
lemma tendsto_b1 (q : ℝ) : Tendsto (fun m => b1 q m / u m) atTop (𝓝 q) := tendsto_A_div q
lemma tendsto_b0 (q : ℝ) : Tendsto (fun m => b0 q m / u m) atTop (𝓝 (1 - q)) := tendsto_A_div (1 - q)

lemma tendsto_lam (hq : q < 1 / 2) (hs : 1 / 2 < s) :
    Tendsto (lam q s) atTop
      (𝓝 (((1 - q) - q) / (((s - (1 - s)) + (1 - q)) - q))) := by
  have h := ((tendsto_b0 q).sub (tendsto_b1 q)).div
    ((((tendsto_a1 s).sub (tendsto_a0 s)).add (tendsto_b0 q)).sub (tendsto_b1 q))
    (by linarith)
  refine h.congr fun m => ?_
  have hu := (u_pos m).ne'
  unfold lam
  simp only [Pi.div_apply]
  field_simp

/-- **γ/u → 1/2.** -/
theorem tendsto_gam_div_u (hq : q < 1 / 2) (hs : 1 / 2 < s) :
    Tendsto (fun m => gam q s m / u m) atTop (𝓝 (1 / 2)) := by
  have h := ((tendsto_lam hq hs).mul (tendsto_a1 s)).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_lam hq hs)).mul (tendsto_b1 q))
  have hL : ((1 - q) - q) / (((s - (1 - s)) + (1 - q)) - q) * s +
      (1 - ((1 - q) - q) / (((s - (1 - s)) + (1 - q)) - q)) * q = 1 / 2 := by
    have : ((s - (1 - s)) + (1 - q)) - q ≠ 0 := by linarith
    field_simp; ring
  rw [hL] at h
  refine h.congr fun m => ?_
  have hu := (u_pos m).ne'
  unfold gam
  field_simp

/-- **β/u → max{1-s,q}.** -/
theorem tendsto_bet_div_u (q s : ℝ) :
    Tendsto (fun m => bet q s m / u m) atTop (𝓝 (max (1 - s) q)) := by
  have h := (tendsto_a0 s).max (tendsto_b1 q)
  refine h.congr fun m => ?_
  unfold bet
  exact max_div_div_right (u_pos m).le _ _

/-- the limiting ratio of `(γ-β)/u`. -/
theorem tendsto_gap_div_u (hq : q < 1 / 2) (hs : 1 / 2 < s) :
    Tendsto (fun m => (gam q s m - bet q s m) / u m) atTop (𝓝 (1 / 2 - max (1 - s) q)) := by
  refine ((tendsto_gam_div_u hq hs).sub (tendsto_bet_div_u q s)).congr fun m => ?_
  rw [sub_div]

lemma gapL_pos (hq : q < 1 / 2) (hs : 1 / 2 < s) : 0 < 1 / 2 - max (1 - s) q := by
  have : max (1 - s) q < 1 / 2 := max_lt (by linarith) hq
  linarith

/-- **γ - β = Θ(2^{-m})** with explicit constants: eventually
`(L/2) u ≤ γ - β ≤ 2 L u`, where `L = 1/2 - max{1-s,q} > 0` and `u = 2^{-(m-1)}`. -/
theorem gap_two_sided (hq : q < 1 / 2) (hs : 1 / 2 < s) :
    ∀ᶠ m : ℕ in atTop,
      (1 / 2 - max (1 - s) q) / 2 * u m ≤ gam q s m - bet q s m ∧
      gam q s m - bet q s m ≤ 2 * (1 / 2 - max (1 - s) q) * u m := by
  have hL := gapL_pos hq hs
  have ht := tendsto_gap_div_u hq hs
  filter_upwards [ht.eventually_const_lt (show (1 / 2 - max (1 - s) q) / 2 < _ by linarith),
    ht.eventually_lt_const (show _ < 2 * (1 / 2 - max (1 - s) q) by linarith)] with m h1 h2
  have hu := u_pos m
  rw [lt_div_iff₀ hu] at h1
  rw [div_lt_iff₀ hu] at h2
  exact ⟨h1.le, h2.le⟩

/-- Θ form: `γ - β =Θ 2^{-m}`. -/
theorem gap_isTheta (hq : q < 1 / 2) (hs : 1 / 2 < s) :
    Asymptotics.IsTheta atTop (fun m : ℕ => gam q s m - bet q s m)
      (fun m : ℕ => ((1 : ℝ) / 2) ^ m) := by
  have hL := gapL_pos hq hs
  have hev := gap_two_sided hq hs
  constructor
  · refine Asymptotics.IsBigO.of_bound (2 * (2 * (1 / 2 - max (1 - s) q))) ?_
    filter_upwards [hev] with m ⟨h1, h2⟩
    have hu := u_pos m
    have hp : 0 < ((1:ℝ) / 2) ^ m := by positivity
    have hu' : u m = 2 * (1 / 2 : ℝ) ^ m := rfl
    have hpos : 0 ≤ gam q s m - bet q s m := by nlinarith
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg hp.le]
    rw [hu'] at h2; nlinarith
  · refine Asymptotics.IsBigO.of_bound (2 / (1 / 2 - max (1 - s) q)) ?_
    filter_upwards [hev] with m ⟨h1, h2⟩
    have hu := u_pos m
    have hp : 0 < ((1:ℝ) / 2) ^ m := by positivity
    have hu' : u m = 2 * (1 / 2 : ℝ) ^ m := rfl
    have hpos : 0 ≤ gam q s m - bet q s m := by nlinarith
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg hp.le]
    rw [hu'] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith


/-! ### Shot budget -/

lemma amax_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ amax m ∧ amax m ≤ Real.log 2 := by
  have h1 := u_le_half hm; have h2 := u_pos m
  unfold amax
  constructor
  · have : Real.log (1 - u m) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  · have : Real.log (1 / 2) ≤ Real.log (1 - u m) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at this
    linarith

/-- The budget `N_tot` makes the ratio bound (h2-reference-ratio) at most `1/2`:
`(m w/(Δ q^m)) e^{a_max - N(γ-β)} ≤ 1/2`. -/
theorem ntot_ratio_le_half (hq0 : 0 < q) (hq : q < 1 / 2) (hs : 1 / 2 < s) (hs1 : s ≤ 1)
    {w D : ℝ} (hw : 0 < w) (hD : 0 < D) {m : ℕ} (hm : 2 ≤ m) :
    (m * w / (D * q ^ m)) *
      Real.exp (amax m - (Ntot w D q s m : ℝ) * (gam q s m - bet q s m)) ≤ 1 / 2 := by
  have hg := gam_gt_bet hq0 hq hs hs1 hm
  have hgap : 0 < gam q s m - bet q s m := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hX : 0 < 2 * m * w / (D * q ^ m) := by positivity
  have hN : Real.log (2 * m * w / (D * q ^ m)) + amax m ≤
      (Ntot w D q s m : ℝ) * (gam q s m - bet q s m) := by
    have := Nat.le_ceil ((Real.log (2 * m * w / (D * q ^ m)) + amax m) / (gam q s m - bet q s m))
    unfold Ntot
    rwa [div_le_iff₀ hgap] at this
  have h1 : Real.exp (amax m - (Ntot w D q s m : ℝ) * (gam q s m - bet q s m)) ≤
      (2 * m * w / (D * q ^ m))⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hX), Real.log_inv]
    apply Real.exp_le_exp.mpr; linarith
  have h2 : (m * w / (D * q ^ m)) * (2 * m * w / (D * q ^ m))⁻¹ = 1 / 2 := by
    field_simp
  calc _ ≤ (m * w / (D * q ^ m)) * (2 * m * w / (D * q ^ m))⁻¹ := by
        apply mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 2 := h2

/-- **N_tot = O(2^m [m + log m])** (upper bound, `m → ∞`, `q,s,w_loc,Δ_loc` fixed). -/
theorem ntot_isBigO (hq0 : 0 < q) (hq : q < 1 / 2) (hs : 1 / 2 < s) (hs1 : s ≤ 1)
    {w D : ℝ} (hw : 0 < w) (hD : 0 < D) :
    Asymptotics.IsBigO atTop (fun m : ℕ => (Ntot w D q s m : ℝ))
      (fun m : ℕ => (2 : ℝ) ^ m * ((m : ℝ) + Real.log m)) := by
  set L := 1 / 2 - max (1 - s) q with hLdef
  have hL : 0 < L := gapL_pos hq hs
  set K1 := |Real.log (2 * w / D)| + (-Real.log q) + 2 with hK1
  have hlq : 0 < -Real.log q := by
    have := Real.log_neg hq0 (by linarith); linarith
  have hK1pos : 0 < K1 := by positivity
  refine Asymptotics.IsBigO.of_bound (K1 / L + 1) ?_
  filter_upwards [gap_two_sided hq hs, eventually_ge_atTop 2] with m ⟨h1, _⟩ hm
  have hg := gam_gt_bet hq0 hq hs hs1 hm
  have hgap : 0 < gam q s m - bet q s m := by linarith
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hmr
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogm0 : 0 < Real.log m := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogm
  set S : ℝ := (m : ℝ) + Real.log m with hS
  have hS1 : 1 ≤ S := by linarith
  have hu' : u m = 2 * (1 / 2 : ℝ) ^ m := rfl
  have hp : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < 2 ^ m := by positivity
  -- numerator bound
  have hnum : Real.log (2 * m * w / (D * q ^ m)) + amax m ≤ K1 * S := by
    have e : Real.log (2 * m * w / (D * q ^ m)) =
        Real.log (2 * w / D) + Real.log m + m * (-Real.log q) := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have : 2 * m * w / (D * q ^ m) = (2 * w / D) * m * (q ^ m)⁻¹ := by
        field_simp
      rw [this, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hm0, Real.log_inv, Real.log_pow]
      ring
    rw [e]
    have a1 := amax_nonneg hm
    have b1 : Real.log (2 * w / D) ≤ |Real.log (2 * w / D)| * S := by
      have := le_abs_self (Real.log (2 * w / D))
      nlinarith [abs_nonneg (Real.log (2 * w / D))]
    have c1 : (m : ℝ) * (-Real.log q) ≤ (-Real.log q) * S := by nlinarith
    nlinarith
  have hxle : (Real.log (2 * m * w / (D * q ^ m)) + amax m) / (gam q s m - bet q s m)
      ≤ K1 * S / (L / 2 * u m) := by
    apply div_le_div₀ (mul_nonneg hK1pos.le (by linarith)) hnum (by have := u_pos m; positivity) h1
  have hxle2 : K1 * S / (L / 2 * u m) = K1 / L * (2 ^ m * S) := by
    rw [hu']
    have : (1 / 2 : ℝ) ^ m = (2 ^ m)⁻¹ := by rw [one_div, inv_pow]
    rw [this]; field_simp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg h2pos.le (by linarith))]
  unfold Ntot
  set x := (Real.log (2 * m * w / (D * q ^ m)) + amax m) / (gam q s m - bet q s m) with hx
  have hrhs : 0 ≤ (K1 / L + 1) * (2 ^ m * S) :=
    mul_nonneg (by positivity) (mul_nonneg h2pos.le (by linarith))
  by_cases hx0 : 0 ≤ x
  · have := Nat.ceil_lt_add_one hx0
    have h3 : (1 : ℝ) ≤ 2 ^ m * S := by
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  · have : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    rw [this]; simpa using hrhs

end H2Asymptotics
end ASQCI
