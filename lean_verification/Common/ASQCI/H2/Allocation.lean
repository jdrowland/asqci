import Mathlib

/-!
# H2 chain: shot allocation and the sufficient ratio bound (Appendix C.2)

No-hit exponents `aa`, the rounded allocation `N0 + N1 = N_tot` between the two circuits that are
sampled in the pooled QSCI, and the resulting pooled and single-circuit missing-mass bounds.
Establishes that the shot budget `N_tot` of eqn:h2-sufficient-shot-budget makes the ratio bound
(eqn:h2-reference-ratio) at most `1/2`, and that `N_tot = O(2^m [m + log m])`.
-/

open Filter Topology

namespace ASQCI
namespace H2Alloc

/-- `aa p u = -log (1 - p u)`: the exponent of the no-hit probability of a configuration
sampled with probability `p u` per shot. -/
noncomputable def aa (p u : ℝ) : ℝ := -Real.log (1 - p * u)

noncomputable def a1 (s u : ℝ) : ℝ := aa s u
noncomputable def a0 (s u : ℝ) : ℝ := aa (1 - s) u
noncomputable def b1 (q u : ℝ) : ℝ := aa q u
noncomputable def b0 (q u : ℝ) : ℝ := aa (1 - q) u
/-- `a_max = -log (1 - u)`. -/
noncomputable def amax (u : ℝ) : ℝ := -Real.log (1 - u)

noncomputable def lam (q s u : ℝ) : ℝ := (b0 q u - b1 q u) / (a1 s u - a0 s u + b0 q u - b1 q u)
noncomputable def gam (q s u : ℝ) : ℝ := lam q s u * a1 s u + (1 - lam q s u) * b1 q u
noncomputable def bet (q s u : ℝ) : ℝ := max (a0 s u) (b1 q u)

lemma aa_pos {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hpu : p * u < 1) : 0 < aa p u := by
  unfold aa
  have : 1 - p * u < 1 := by nlinarith [mul_pos hp hu]
  have := Real.log_neg (by linarith [mul_pos hp hu] : 0 < 1 - p * u) this
  linarith

lemma aa_lt {p p' u : ℝ} (hu : 0 < u) (hp : p < p') (hpu : p' * u < 1) :
    aa p u < aa p' u := by
  unfold aa
  have h1 : 1 - p' * u < 1 - p * u := by nlinarith
  have h2 : 0 < 1 - p' * u := by linarith
  have := Real.log_lt_log h2 h1
  linarith

lemma aa_le {p p' u : ℝ} (hu : 0 < u) (hp : p ≤ p') (hpu : p' * u < 1) :
    aa p u ≤ aa p' u := by
  unfold aa
  have h1 : 1 - p' * u ≤ 1 - p * u := by nlinarith
  have h2 : 0 < 1 - p' * u := by linarith
  have := Real.log_le_log h2 h1
  linarith

lemma amax_eq (u : ℝ) : amax u = aa 1 u := by simp [amax, aa]

/-- Basic facts on the allocation fraction. -/
theorem alloc_basic {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s < 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) :
    0 < lam q s u ∧ lam q s u < 1 ∧ b1 q u < a1 s u ∧ a0 s u < b0 q u ∧
    gam q s u = lam q s u * a0 s u + (1 - lam q s u) * b0 q u ∧
    bet q s u < gam q s u := by
  have hqu : q * u < 1 := by nlinarith
  have hsu : s * u < 1 := by nlinarith
  have h1qu : (1 - q) * u < 1 := by nlinarith
  have h1su : (1 - s) * u < 1 := by nlinarith
  have hb : b1 q u < a1 s u := aa_lt hu (by linarith) hsu
  have ha : a0 s u < b0 q u := aa_lt hu (by linarith) h1qu
  have hb10 : b1 q u < b0 q u := aa_lt hu (by linarith) h1qu
  have ha10 : a0 s u < a1 s u := aa_lt hu (by linarith) hsu
  have hnum : 0 < b0 q u - b1 q u := by linarith
  have hden : 0 < a1 s u - a0 s u + b0 q u - b1 q u := by linarith
  have hl0 : 0 < lam q s u := div_pos hnum hden
  have hl1 : lam q s u < 1 := by
    unfold lam; rw [div_lt_one hden]; linarith
  have hlh : lam q s u * (a1 s u - a0 s u + b0 q u - b1 q u) = b0 q u - b1 q u := by
    unfold lam; field_simp
  have hg : gam q s u = lam q s u * a0 s u + (1 - lam q s u) * b0 q u := by
    unfold gam; nlinarith [hlh]
  refine ⟨hl0, hl1, hb, ha, hg, ?_⟩
  unfold bet
  refine max_lt ?_ ?_
  · rw [hg]; nlinarith
  · unfold gam; nlinarith


/-- Rounding: with `N0 = ⌊λ N + 1/2⌋`, `N1 = N - N0`, the exponents of the pooled no-hit
probability of the two classes of paired configurations (`x₁ = 1` resp. `x₁ = 0`) are at least
`N γ - a_max`. -/
theorem round_exponent {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s < 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (N : ℕ) :
    ⌊lam q s u * N + 1/2⌋₊ ≤ N ∧
    (N : ℝ) * gam q s u - amax u ≤
      (⌊lam q s u * N + 1/2⌋₊ : ℝ) * a1 s u + ((N : ℝ) - ⌊lam q s u * N + 1/2⌋₊) * b1 q u ∧
    (N : ℝ) * gam q s u - amax u ≤
      (⌊lam q s u * N + 1/2⌋₊ : ℝ) * a0 s u + ((N : ℝ) - ⌊lam q s u * N + 1/2⌋₊) * b0 q u := by
  obtain ⟨hl0, hl1, hb, ha, hg, hbg⟩ := alloc_basic hq0 hq hs hs1 hu hu2
  set l := lam q s u with hl
  set N0 : ℕ := ⌊l * N + 1/2⌋₊ with hN0
  have hnn : 0 ≤ l * N + 1/2 := by positivity
  have hf1 : (N0 : ℝ) ≤ l * N + 1/2 := Nat.floor_le hnn
  have hf2 : l * N + 1/2 < N0 + 1 := Nat.lt_floor_add_one _
  have hNN : N0 ≤ N := by
    have : (N0 : ℝ) < N + 1 := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have : N0 < N + 1 := by exact_mod_cast this
    omega
  refine ⟨hNN, ?_, ?_⟩
  · -- x₁ = 1
    have hamax : a1 s u ≤ amax u := by rw [amax_eq]; exact aa_le hu hs1.le (by nlinarith)
    have hb1 : 0 < b1 q u := aa_pos hq0 hu (by nlinarith)
    have hd : 0 < a1 s u - b1 q u := by linarith
    have e : (N0 : ℝ) * a1 s u + ((N : ℝ) - N0) * b1 q u
        = N * gam q s u + (N0 - l * N) * (a1 s u - b1 q u) := by
      unfold gam; rw [← hl]; ring
    rw [e]
    have : -(1/2 : ℝ) ≤ N0 - l * N := by linarith
    nlinarith
  · have hamax : b0 q u ≤ amax u := by rw [amax_eq]; exact aa_le hu (by linarith) (by nlinarith)
    have ha0 : 0 < a0 s u := aa_pos (by linarith) hu (by nlinarith)
    have hd : 0 < b0 q u - a0 s u := by linarith
    have e : (N0 : ℝ) * a0 s u + ((N : ℝ) - N0) * b0 q u
        = N * gam q s u - (N0 - l * N) * (b0 q u - a0 s u) := by
      rw [hg]; ring
    rw [e]
    have : (N0 : ℝ) - l * N ≤ 1/2 := by linarith
    nlinarith


lemma pow_eq_exp {p u : ℝ} (h : 0 < 1 - p * u) (n : ℝ) :
    Real.exp (-(n * aa p u)) = (1 - p * u) ^ n := by
  unfold aa
  rw [show -(n * -Real.log (1 - p * u)) = Real.log (1 - p * u) * n by ring, Real.rpow_def_of_pos h]

lemma npow_eq_exp {p u : ℝ} (h : 0 < 1 - p * u) (n : ℕ) :
    Real.exp (-((n : ℝ) * aa p u)) = (1 - p * u) ^ n := by
  rw [pow_eq_exp h, Real.rpow_natCast]

/-- Pooled no-hit probabilities of the paired configurations (`x₁ = 1`, `x₁ = 0`)
are at most `exp(-Nγ + a_max)`. -/
theorem pooled_bound {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s < 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (N : ℕ) :
    (1 - s * u) ^ ⌊lam q s u * N + 1/2⌋₊ * (1 - q * u) ^ (N - ⌊lam q s u * N + 1/2⌋₊)
        ≤ Real.exp (-(N * gam q s u) + amax u) ∧
    (1 - (1 - s) * u) ^ ⌊lam q s u * N + 1/2⌋₊ * (1 - (1 - q) * u) ^ (N - ⌊lam q s u * N + 1/2⌋₊)
        ≤ Real.exp (-(N * gam q s u) + amax u) := by
  obtain ⟨hNN, h1, h2⟩ := round_exponent hq0 hq hs hs1 hu hu2 N
  set N0 := ⌊lam q s u * N + 1/2⌋₊
  have hc : ((N - N0 : ℕ) : ℝ) = (N : ℝ) - N0 := by push_cast [hNN]; ring
  have p1 : 0 < 1 - s * u := by nlinarith
  have p2 : 0 < 1 - q * u := by nlinarith
  have p3 : 0 < 1 - (1 - s) * u := by nlinarith
  have p4 : 0 < 1 - (1 - q) * u := by nlinarith
  constructor
  · rw [← npow_eq_exp p1, ← npow_eq_exp p2, ← Real.exp_add, hc]
    apply Real.exp_le_exp.mpr
    unfold a1 b1 at h1; linarith
  · rw [← npow_eq_exp p3, ← npow_eq_exp p4, ← Real.exp_add, hc]
    apply Real.exp_le_exp.mpr
    unfold a0 b0 at h2; linarith

/-- Single-circuit bounds: at depth `j ≥ 1` the all-antibonding configuration (ground weight `q^m`,
sampling probability `2^j/2^m q^j`) and at depth 0 the configuration `(0,1,…,1)` (ground weight
`(1-q) q^(m-1)`, probability `(1-s) u`), with `u = 1/2^(m-1)`. -/
theorem single_bound {q s : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (_hs1 : s < 1)
    (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m →
      q ^ m * Real.exp (-(N * bet q s (1 / 2 ^ (m - 1)))) ≤
        q ^ m * (1 - 2 ^ j / 2 ^ m * q ^ j) ^ N) ∧
    q ^ m * Real.exp (-(N * bet q s (1 / 2 ^ (m - 1)))) ≤
      (1 - q) * q ^ (m - 1) * (1 - (1 - s) * (1 / 2 ^ (m - 1))) ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  simp only [Nat.add_sub_cancel]
  set u : ℝ := 1 / 2 ^ k with hudef
  have hu : 0 < u := by positivity
  have hu2 : u ≤ 1/2 := by
    rw [hudef, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2:ℝ) ≤ 2 ^ k := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hqk : 0 < q ^ (k+1) := by positivity
  have hb1 : b1 q u ≤ bet q s u := le_max_right _ _
  have ha0 : a0 s u ≤ bet q s u := le_max_left _ _
  have p2 : 0 < 1 - q * u := by nlinarith
  have p3 : 0 < 1 - (1 - s) * u := by nlinarith
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · intro j hj1 hjm
    apply mul_le_mul_of_nonneg_left _ hqk.le
    have hpj : 2 ^ j / 2 ^ (k+1) * q ^ j ≤ q * u := by
      have e : (2:ℝ) ^ j / 2 ^ (k+1) * q ^ j = (2 * q) ^ (j - 1) * (q * u) := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel, hudef, mul_pow, pow_succ]
        field_simp
      rw [e]
      have : (2 * q) ^ (j - 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have : 0 ≤ q * u := by positivity
      nlinarith
    have hpj0 : 0 ≤ 2 ^ j / 2 ^ (k+1) * q ^ j := by positivity
    calc Real.exp (-(N * bet q s u)) ≤ Real.exp (-(N * b1 q u)) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = (1 - q * u) ^ N := npow_eq_exp p2 N
      _ ≤ _ := pow_le_pow_left₀ p2.le (by linarith) N
  · have hw : q ^ (k+1) ≤ (1 - q) * q ^ k := by
      rw [pow_succ]; nlinarith [pow_pos hq0 k]
    calc q ^ (k+1) * Real.exp (-(N * bet q s u))
        ≤ ((1 - q) * q ^ k) * Real.exp (-(N * a0 s u)) := by
          apply mul_le_mul hw (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
          have : 0 < 1 - q := by linarith
          positivity
      _ = _ := by rw [show Real.exp (-(N * a0 s u)) = (1 - (1 - s) * u) ^ N from npow_eq_exp p3 N]


/-- The ratio inequality (eqn:h2-reference-ratio), abstract in the spectral/missing-mass data. -/
theorem ratio_bound {W Δ Δl w Mp Mmin q g b A : ℝ} (m N : ℕ) (hq : 0 < q) (hw : 0 < w)
    (hΔl : 0 < Δl) (hΔ : Δl ≤ Δ) (_hW0 : 0 ≤ W) (hW : W ≤ m * w)
    (hMp0 : 0 ≤ Mp) (hMp : Mp ≤ Real.exp (-(N * g) + A))
    (hMmin : q ^ m * Real.exp (-(N * b)) ≤ Mmin) :
    W * Mp / (Δ * Mmin) ≤ m * w / (Δl * q ^ m) * Real.exp (A - N * (g - b)) := by
  have hqm : 0 < q ^ m := pow_pos hq m
  have hE : 0 < Real.exp (-(N * b)) := Real.exp_pos _
  have hd : 0 < Δl * (q ^ m * Real.exp (-(N * b))) := by positivity
  have hnum : W * Mp ≤ m * w * Real.exp (-(N * g) + A) := by
    apply mul_le_mul hW hMp hMp0 (by positivity)
  calc W * Mp / (Δ * Mmin)
      ≤ (m * w * Real.exp (-(N * g) + A)) / (Δl * (q ^ m * Real.exp (-(N * b)))) := by
        apply div_le_div₀ (by positivity) hnum hd
        apply mul_le_mul hΔ hMmin (by positivity) (by linarith)
    _ = m * w / (Δl * q ^ m) * Real.exp (A - N * (g - b)) := by
        have : Real.exp (A - N * (g - b)) = Real.exp (-(N * g) + A) / Real.exp (-(N * b)) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [this]; field_simp

/-- The budget `N_tot ≥ (log[2 m w/(Δ q^m)] + a_max)/(γ-β)` makes the ratio bound `≤ 1/2`. -/
theorem budget_half {Δl w q g b A : ℝ} (m N : ℕ) (hm : 0 < m) (hq : 0 < q) (hw : 0 < w)
    (hΔl : 0 < Δl) (hgb : 0 < g - b)
    (hN : (Real.log (2 * m * w / (Δl * q ^ m)) + A) / (g - b) ≤ N) :
    m * w / (Δl * q ^ m) * Real.exp (A - N * (g - b)) ≤ 1 / 2 := by
  have hX : 0 < 2 * (m:ℝ) * w / (Δl * q ^ m) := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    positivity
  have h1 : Real.log (2 * m * w / (Δl * q ^ m)) + A ≤ N * (g - b) := by
    rwa [div_le_iff₀ hgb] at hN
  have h2 : Real.exp (A - N * (g - b)) ≤ Real.exp (-Real.log (2 * m * w / (Δl * q ^ m))) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hX] at h2
  have hY : 0 < (m:ℝ) * w / (Δl * q ^ m) := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    positivity
  calc (m:ℝ) * w / (Δl * q ^ m) * Real.exp (A - N * (g - b))
      ≤ m * w / (Δl * q ^ m) * (2 * m * w / (Δl * q ^ m))⁻¹ := mul_le_mul_of_nonneg_left h2 hY.le
    _ = 1 / 2 := by
        have : (0:ℝ) < m := by exact_mod_cast hm
        field_simp


lemma tendsto_aa_div (p : ℝ) : Tendsto (fun u => aa p u / u) (𝓝[>] 0) (𝓝 p) := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - p * u) (-p) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul p).const_sub 1
    simpa using this
  have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - p * u)) (-p / (1 - p * 0)) 0 :=
    h1.log (by simp)
  have h3 : HasDerivAt (fun u : ℝ => aa p u) p 0 := by
    have := h2.fun_neg
    simpa [aa] using this
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.mp h3)
  have h5 := h4.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  refine h5.congr' ?_
  filter_upwards with u
  simp [aa, div_eq_inv_mul]

lemma tendsto_gam_bet (q s : ℝ) (hq : q < 1/2) (hs : 1/2 < s) :
    Tendsto (fun u => gam q s u / u) (𝓝[>] 0) (𝓝 (1/2)) ∧
    Tendsto (fun u => bet q s u / u) (𝓝[>] 0) (𝓝 (max (1 - s) q)) := by
  have hA1 := tendsto_aa_div s
  have hA0 := tendsto_aa_div (1 - s)
  have hB1 := tendsto_aa_div q
  have hB0 := tendsto_aa_div (1 - q)
  have hnum := hB0.sub hB1
  have hden := ((hA1.sub hA0).add hB0).sub hB1
  have hd0 : (s - (1 - s) + (1 - q) - q) ≠ 0 := by intro h; linarith
  have hlam : Tendsto (fun u => lam q s u) (𝓝[>] 0)
      (𝓝 (((1 - q) - q) / (s - (1 - s) + (1 - q) - q))) := by
    have := hnum.div hden hd0
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp only [Pi.div_apply]
    unfold lam a1 a0 b1 b0
    field_simp
  constructor
  · have := (hlam.mul hA1).add ((tendsto_const_nhds (x := (1:ℝ))).sub hlam |>.mul hB1)
    refine (this.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      unfold gam a1 b1
      field_simp
    · congr 1
      field_simp
      ring
  · have := hA0.max hB1
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    unfold bet a0 b1
    rw [max_div_div_right hu.le]


/-- `u_m = 2^{-(m-1)}`. -/
noncomputable def um (m : ℕ) : ℝ := 1 / 2 ^ (m - 1)

lemma um_pos (m : ℕ) : 0 < um m := by unfold um; positivity

lemma um_le_half {m : ℕ} (hm : 2 ≤ m) : um m ≤ 1/2 := by
  unfold um
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (2:ℝ) ≤ 2 ^ (m - 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

lemma tendsto_um : Tendsto um atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall um_pos⟩
  unfold um
  have h : Tendsto (fun m : ℕ => (2:ℝ) ^ (m - 1)) atTop atTop := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    exact this.comp (tendsto_sub_atTop_nat 1)
  have := h.inv_tendsto_atTop
  simp only [one_div]
  exact this

/-- `γ_m - β_m = Θ(2^{-m})` (two-sided, explicit constants, eventually in `m`), for fixed `q < 1/2 < s < 1`. -/
theorem gap_theta {q s : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (_hs1 : s < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∀ m ≥ m0,
      c * um m ≤ gam q s (um m) - bet q s (um m) ∧
      gam q s (um m) - bet q s (um m) ≤ C * um m := by
  obtain ⟨hg, hb⟩ := tendsto_gam_bet q s hq hs
  have hg' := hg.comp tendsto_um
  have hb' := hb.comp tendsto_um
  set δ : ℝ := 1/2 - max (1 - s) q with hδ
  have hδpos : 0 < δ := by
    have : max (1 - s) q < 1/2 := max_lt (by linarith) hq
    linarith
  have hd := hg'.sub hb'
  have e1 : ∀ᶠ m : ℕ in atTop, δ / 2 < (gam q s (um m) / um m - bet q s (um m) / um m) :=
    hd.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ m : ℕ in atTop, (gam q s (um m) / um m - bet q s (um m) / um m) < δ + 1 :=
    hd.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (e1.and (e2.and (eventually_ge_atTop 2)))
  refine ⟨δ / 2, δ + 1, by positivity, by positivity, m0 + 2, by omega, fun m hm => ?_⟩
  obtain ⟨h1, h2, _⟩ := hm0 m (by omega)
  have hu := um_pos m
  rw [← sub_div, lt_div_iff₀ hu] at h1
  rw [← sub_div, div_lt_iff₀ hu] at h2
  exact ⟨h1.le, h2.le⟩


/-- The sufficient shot budget of eqn:h2-sufficient-shot-budget. -/
noncomputable def Ntot (q s Δl w : ℝ) (m : ℕ) : ℕ :=
  ⌈(Real.log (2 * m * w / (Δl * q ^ m)) + amax (um m)) / (gam q s (um m) - bet q s (um m))⌉₊

lemma amax_le_log_two {u : ℝ} (_hu : 0 < u) (hu2 : u ≤ 1/2) : amax u ≤ Real.log 2 := by
  unfold amax
  have h : (1:ℝ)/2 ≤ 1 - u := by linarith
  have := Real.log_le_log (by norm_num) h
  rw [one_div, Real.log_inv] at this
  linarith

/-- `N_tot = O(2^m [m + log m])` for fixed `q, s, w_loc, Δ_loc`. -/
theorem budget_O {q s Δl w : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s < 1)
    (hΔl : 0 < Δl) (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∀ m ≥ m0,
      (Ntot q s Δl w m : ℝ) ≤ C * 2 ^ m * (m + Real.log m) := by
  obtain ⟨c, C1, hc, hC1, m0, hm0, hgap⟩ := gap_theta hq0 hq hs hs1
  set L : ℝ := Real.log (2 * w / Δl) with hL
  set K : ℝ := |L| + Real.log 2 + (-Real.log q) + 1 with hK
  have hlq : 0 < -Real.log q := by
    have := Real.log_neg hq0 (by linarith : q < 1); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by positivity
  refine ⟨K / (2 * c) + 1, by positivity, m0, hm0, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans hm0 hm
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hm1 : (0:ℝ) < m := by linarith
  obtain ⟨hg1, _⟩ := hgap m hm
  obtain ⟨_, _, _, _, _, hbg⟩ := alloc_basic hq0 hq hs hs1 (um_pos m) (um_le_half hm2)
  set D := gam q s (um m) - bet q s (um m) with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hu := um_pos m
  have hcu : 0 < c * um m := by positivity
  -- numerator bound
  have hlog : Real.log (2 * m * w / (Δl * q ^ m)) = L + Real.log m + m * (-Real.log q) := by
    have e : 2 * (m:ℝ) * w / (Δl * q ^ m) = (2 * w / Δl) * m * (q ^ m)⁻¹ := by
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_pow]
    ring
  have hA := amax_le_log_two hu (um_le_half hm2)
  have hmlog : (2:ℝ) ≤ m + Real.log m := by linarith
  have hnum : Real.log (2 * m * w / (Δl * q ^ m)) + amax (um m) ≤ K * (m + Real.log m) := by
    rw [hlog]
    have h1 : L ≤ |L| := le_abs_self L
    have h2 : |L| ≤ |L| * (m + Real.log m) := by nlinarith [abs_nonneg L]
    have h3 : Real.log 2 ≤ Real.log 2 * (m + Real.log m) := by nlinarith
    have h4 : (m:ℝ) * (-Real.log q) ≤ (-Real.log q) * (m + Real.log m) := by nlinarith
    have h5 : Real.log m ≤ 1 * (m + Real.log m) := by nlinarith
    rw [hK]; nlinarith
  have hKm : 0 ≤ K * (m + Real.log m) := by positivity
  have hx : (Real.log (2 * m * w / (Δl * q ^ m)) + amax (um m)) / D ≤
      K * (m + Real.log m) / (c * um m) := by
    calc _ ≤ K * (m + Real.log m) / D := div_le_div_of_nonneg_right hnum hDpos.le
      _ ≤ _ := div_le_div_of_nonneg_left hKm hcu hg1
  have hx0 : 0 ≤ K * (m + Real.log m) / (c * um m) := by positivity
  have hceil : (Ntot q s Δl w m : ℝ) ≤ K * (m + Real.log m) / (c * um m) + 1 := by
    unfold Ntot
    have h1 : ⌈(Real.log (2 * m * w / (Δl * q ^ m)) + amax (um m)) / D⌉₊ ≤
        ⌈K * (m + Real.log m) / (c * um m)⌉₊ := Nat.ceil_mono hx
    have h2 : (⌈K * (m + Real.log m) / (c * um m)⌉₊ : ℝ) < K * (m + Real.log m) / (c * um m) + 1 :=
      Nat.ceil_lt_add_one hx0
    have : (⌈(Real.log (2 * m * w / (Δl * q ^ m)) + amax (um m)) / D⌉₊ : ℝ) ≤
        ⌈K * (m + Real.log m) / (c * um m)⌉₊ := by exact_mod_cast h1
    linarith
  have e : K * (m + Real.log m) / (c * um m) = K / (2 * c) * 2 ^ m * (m + Real.log m) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [um, Nat.add_sub_cancel, pow_succ]
    field_simp
  have h1le : (1:ℝ) ≤ 2 ^ m * (m + Real.log m) := by
    have : (1:ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  rw [e] at hceil
  nlinarith


/-- Capstone: with `N_tot = Ntot`, the pooled/single bounds and the spectral bounds
`W ≤ m w_loc`, `Δ ≥ Δ_loc` give ratio `≤ 1/2`. The missing-mass quantities `Mp`, `Mmin` are
abstract; their hypotheses are exactly the bounds proved in `pooled_bound`/`single_bound`. -/
theorem ratio_le_half {q s Δl w W Δ Mp Mmin : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s)
    (hs1 : s < 1) (hΔl : 0 < Δl) (hw : 0 < w) (m : ℕ) (hm : 2 ≤ m)
    (hΔ : Δl ≤ Δ) (hW0 : 0 ≤ W) (hW : W ≤ m * w) (hMp0 : 0 ≤ Mp)
    (hMp : Mp ≤ Real.exp (-((Ntot q s Δl w m : ℕ) * gam q s (um m)) + amax (um m)))
    (hMmin : q ^ m * Real.exp (-((Ntot q s Δl w m : ℕ) * bet q s (um m))) ≤ Mmin) :
    W * Mp / (Δ * Mmin) ≤ 1 / 2 := by
  obtain ⟨_, _, _, _, _, hbg⟩ := alloc_basic hq0 hq hs hs1 (um_pos m) (um_le_half hm)
  have hgb : 0 < gam q s (um m) - bet q s (um m) := by linarith
  have h1 := ratio_bound m (Ntot q s Δl w m) hq0 hw hΔl hΔ hW0 hW hMp0 hMp hMmin
  refine h1.trans (budget_half m _ (by omega) hq0 hw hΔl hgb ?_)
  unfold Ntot
  exact Nat.le_ceil _

end H2Alloc
end ASQCI
