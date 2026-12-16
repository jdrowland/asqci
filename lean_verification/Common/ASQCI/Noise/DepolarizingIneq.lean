import Mathlib

/-!
# Real-analysis inequalities for Proposition 3

Elementary estimates behind Proposition 3 (global depolarizing channel) in `Noise.Proposition3`:
the one-shot miss probability `1 - q ≤ (1 - 1/D) e^{-ta + t/(D-1)}` for `q = ta + (1-t)/D`
(`miss_le_exp`), the geometric-sum bound and the resulting bound `≤ 2` on the exponential
correction factor (`geom_sum_lt`, `exp_factor_le_two`), the Bernoulli lower bound for the
single-circuit keep probability (`single_hit_lower`, `single_pow_lower`), and the threshold
`p₁ = ⌈(2/(1-f)) ln(4N/(1-f))⌉` beyond which `p N f^p < 1/2` (`pNfp_lt_half`).
-/

namespace ASQCI
namespace DepolarizingIneq

open Real

/-- One-shot miss probability bound; `t = f^j ∈ [0,1]`, `a = |⟨z|ψ_j⟩|² ∈ [0,1]`,
`D = 2^n > 1`, `q = t a + (1-t)/D`. -/
theorem miss_le_exp (D t a : ℝ) (hD : 1 < D) (ht0 : 0 ≤ t) (ha0 : 0 ≤ a) :
    1 - (t * a + (1 - t) * (1 / D)) ≤ (1 - 1 / D) * Real.exp (-(t * a) + t / (D - 1)) := by
  have hc : 0 < D - 1 := by linarith
  have hD0 : 0 < D := by linarith
  set u : ℝ := t * (a * D - 1) / (D - 1) with hu
  have h1 : 1 - (t * a + (1 - t) * (1 / D)) = (1 - 1 / D) * (1 - u) := by
    rw [hu]; field_simp; ring
  have h2 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u); linarith
  have h3 : -u ≤ -(t * a) + t / (D - 1) := by
    have : -u = -(t * a * D / (D - 1)) + t / (D - 1) := by
      rw [hu]; field_simp; ring
    rw [this]
    have : t * a ≤ t * a * D / (D - 1) := by
      rw [le_div_iff₀ hc]
      have : 0 ≤ t * a := mul_nonneg ht0 ha0
      nlinarith
    linarith
  have h4 : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := by rw [div_lt_one hD0]; exact hD
    linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.mpr h3)) h4.le

/-- Geometric sum bound: `∑_{j=1}^p f^j < f/(1-f)` for `0 < f < 1`. -/
theorem geom_sum_lt (f : ℝ) (hf0 : 0 < f) (hf1 : f < 1) (p : ℕ) :
    ∑ j ∈ Finset.Icc 1 p, f ^ j < f / (1 - f) := by
  have h1f : 0 < 1 - f := by linarith
  have key : ∀ p : ℕ, ∑ j ∈ Finset.Icc 1 p, f ^ j = f * (1 - f ^ p) / (1 - f) := by
    intro p
    induction p with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      field_simp; ring
  rw [key p]
  apply div_lt_div_of_pos_right _ h1f
  have : 0 < f ^ p := pow_pos hf0 p
  nlinarith

/-- The exponential correction factor is at most `2` when `N ≤ (1-f)(D-1) ln 2 / f`. -/
theorem exp_factor_le_two (D f N : ℝ) (p : ℕ) (hD : 1 < D) (hf0 : 0 < f) (hf1 : f < 1)
    (hN0 : 0 ≤ N) (hN : N ≤ (1 - f) * (D - 1) * Real.log 2 / f) :
    Real.exp (N / (D - 1) * ∑ j ∈ Finset.Icc 1 p, f ^ j) ≤ 2 := by
  have hc : 0 < D - 1 := by linarith
  have h1f : 0 < 1 - f := by linarith
  have hs := geom_sum_lt f hf0 hf1 p
  have hs0 : 0 ≤ ∑ j ∈ Finset.Icc 1 p, f ^ j := Finset.sum_nonneg (fun j _ => (pow_pos hf0 j).le)
  have h2 : N / (D - 1) * ∑ j ∈ Finset.Icc 1 p, f ^ j ≤ Real.log 2 := by
    calc N / (D - 1) * ∑ j ∈ Finset.Icc 1 p, f ^ j
        ≤ N / (D - 1) * (f / (1 - f)) :=
          mul_le_mul_of_nonneg_left hs.le (div_nonneg hN0 hc.le)
      _ ≤ Real.log 2 := by
          rw [show N / (D - 1) * (f / (1 - f)) = N * f / ((D - 1) * (1 - f)) by
            field_simp]
          rw [div_le_iff₀ (mul_pos hc h1f)]
          rw [le_div_iff₀ hf0] at hN
          nlinarith
  calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h2
    _ = 2 := Real.exp_log (by norm_num)

/-- Final-depth lower bound for the keep probability of a single configuration. -/
theorem single_hit_lower (D f a : ℝ) (_k : ℕ) (p : ℕ) (_hD : 1 < D) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (ha1 : a ≤ 1) :
    (1 - 1 / D) * (1 - f ^ p) ≤ 1 - (f ^ p * a + (1 - f ^ p) * (1 / D)) := by
  have hfp0 : 0 ≤ f ^ p := pow_nonneg hf0 p
  have hfp1 : f ^ p ≤ 1 := pow_le_one₀ hf0 hf1
  nlinarith

/-- Bernoulli lower bound for the single-circuit probability of keeping a configuration over `k`
independent shots. -/
theorem single_pow_lower (D f a : ℝ) (k p : ℕ) (hD : 1 < D) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (ha1 : a ≤ 1) :
    (1 - 1 / D) ^ k * (1 - (k : ℝ) * f ^ p) ≤
      (1 - (f ^ p * a + (1 - f ^ p) * (1 / D))) ^ k := by
  have hfp0 : 0 ≤ f ^ p := pow_nonneg hf0 p
  have hfp1 : f ^ p ≤ 1 := pow_le_one₀ hf0 hf1
  have hD0 : 0 < D := by linarith
  have h4 : 0 ≤ 1 - 1 / D := by
    have : 1 / D ≤ 1 := by rw [div_le_one hD0]; exact hD.le
    linarith
  have hc := single_hit_lower D f a k p hD hf0 hf1 ha1
  have hB : 1 - (k : ℝ) * f ^ p ≤ (1 - f ^ p) ^ k := by
    have := one_add_mul_le_pow (a := -f ^ p) (by linarith) k
    simpa [sub_eq_add_neg, mul_comm] using this
  calc (1 - 1 / D) ^ k * (1 - (k : ℝ) * f ^ p)
      ≤ (1 - 1 / D) ^ k * (1 - f ^ p) ^ k :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg h4 k)
    _ = ((1 - 1 / D) * (1 - f ^ p)) ^ k := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg h4 (by linarith)) hc k

/-- Monotonicity of `x e^{-a x}` beyond `1/a`. -/
theorem mul_exp_antitone (a x y : ℝ) (ha : 0 < a) (hy : 1 / a ≤ y) (hxy : y ≤ x) :
    x * Real.exp (-(a * x)) ≤ y * Real.exp (-(a * y)) := by
  have hay : 1 ≤ a * y := by
    have := (div_le_iff₀ ha).mp hy
    linarith [mul_comm a y]
  have hy0 : 0 < y := by
    have : 0 < 1 / a := by positivity
    linarith
  have he : a * (x - y) + 1 ≤ Real.exp (a * (x - y)) := Real.add_one_le_exp _
  have : x ≤ y * Real.exp (a * (x - y)) := by nlinarith
  have e1 : Real.exp (-(a * x)) = Real.exp (-(a * y)) * Real.exp (-(a * (x - y))) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (a * (x - y)) * Real.exp (-(a * (x - y))) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-(a * (x - y))) := Real.exp_pos _
  calc x * Real.exp (-(a * x)) ≤ (y * Real.exp (a * (x - y))) * Real.exp (-(a * x)) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = y * Real.exp (-(a * y)) * (Real.exp (a * (x - y)) * Real.exp (-(a * (x - y)))) := by
        rw [e1]; ring
    _ = _ := by rw [e2]; ring

/-- `p̂ = (2/a) ln(4N/a)` exceeds `1/a`. -/
theorem phat_gt (a N : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hN : 1 ≤ N) :
    1 / a < 2 / a * Real.log (4 * N / a) := by
  have h4 : 4 < 4 * N / a := by
    rw [lt_div_iff₀ ha0]; nlinarith
  have hl : (1:ℝ) < Real.log (4 * N / a) := by
    have h : Real.exp 1 < 4 * N / a := by
      have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) h
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right ha0]
  linarith

/-- `p̂ e^{-a p̂} < 1/(2N)` for `p̂ = (2/a) ln(4N/a)`. -/
theorem phat_exp_lt (a N : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hN : 1 ≤ N) :
    (2 / a * Real.log (4 * N / a)) * Real.exp (-(a * (2 / a * Real.log (4 * N / a)))) <
      1 / (2 * N) := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < 4 * N / a := by positivity
  have e : Real.exp (-(a * (2 / a * Real.log (4 * N / a)))) = (a / (4 * N)) ^ 2 := by
    have : -(a * (2 / a * Real.log (4 * N / a))) = (2:ℕ) * Real.log (a / (4 * N)) := by
      rw [show a / (4 * N) = (4 * N / a)⁻¹ by rw [inv_div], Real.log_inv]
      push_cast; field_simp
    rw [this, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  rw [e]
  have hlt : Real.log (4 * N / a) < 4 * N / a := by
    have := Real.log_lt_sub_one_of_pos hx (by
      intro h; have : (4 * N / a) = 1 := h
      have h4 : 4 < 4 * N / a := by rw [lt_div_iff₀ ha0]; nlinarith
      linarith)
    linarith
  have : (2 / a * Real.log (4 * N / a)) * (a / (4 * N)) ^ 2
      = a * Real.log (4 * N / a) / (8 * N ^ 2) := by
    field_simp; ring
  rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : a * Real.log (4 * N / a) < a * (4 * N / a) :=
    mul_lt_mul_of_pos_left hlt ha0
  have h3 : a * (4 * N / a) = 4 * N := by field_simp
  nlinarith

/-- Every `p ≥ ⌈p̂⌉` (with `a = 1 - f`) has `p N f^p < 1/2`. -/
theorem pNfp_lt_half (f N : ℝ) (p : ℕ) (hf0 : 0 < f) (hf1 : f < 1) (hN : 1 ≤ N)
    (hp : (⌈2 / (1 - f) * Real.log (4 * N / (1 - f))⌉₊ : ℕ) ≤ p) :
    (p : ℝ) * N * f ^ p < 1 / 2 := by
  set a := 1 - f with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hN0 : 0 < N := by linarith
  set ph := 2 / a * Real.log (4 * N / a) with hph
  have hpp : ph ≤ p := le_trans (Nat.le_ceil _) (by exact_mod_cast hp)
  have hgt := phat_gt a N ha0 ha1 hN
  have hfe : f ^ p ≤ Real.exp (-(a * p)) := by
    have h1 : f ≤ Real.exp (-a) := by
      have := Real.add_one_le_exp (-a); rw [ha]; linarith
    calc f ^ p ≤ Real.exp (-a) ^ p := pow_le_pow_left₀ hf0.le h1 p
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hmono := mul_exp_antitone a p ph ha0 hgt.le hpp
  have hlt := phat_exp_lt a N ha0 ha1 hN
  have ha' : 0 < 1 / a := by positivity
  have hpos : 0 < (p : ℝ) := by linarith [hgt.le.trans hpp]
  calc (p : ℝ) * N * f ^ p ≤ (p : ℝ) * N * Real.exp (-(a * p)) :=
        mul_le_mul_of_nonneg_left hfe (by positivity)
    _ = N * ((p : ℝ) * Real.exp (-(a * p))) := by ring
    _ ≤ N * (ph * Real.exp (-(a * ph))) := mul_le_mul_of_nonneg_left hmono hN0.le
    _ < N * (1 / (2 * N)) := mul_lt_mul_of_pos_left hlt hN0
    _ = 1 / 2 := by field_simp

end DepolarizingIneq
end ASQCI
