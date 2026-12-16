import Mathlib

/-!
# Elementary inequalities for Theorem 1

Real-analysis lemmas used in the proof of the Theorem 1 expectation bound
(`Theorem1.expected_error_bound`): comparison of a probability with a sampled frequency, the bound
`x e^{-Tx} ≤ 1/(eT)`, the estimates `(1-q)^N ≤ e^{-Nq}` and `(1-2c)^{p/2} ≤ e^{-cp}`, the
Cauchy-Schwarz step for the window average of the Algorithm 2 states, and the arithmetic of the
averaging window `j ∈ [⌊p/2⌋+1, p]`.
-/

namespace ASQCI
namespace Elementary

open Finset

/-- `μ ≤ 2π + 2(√μ - √π)²` for nonnegative `μ`, `π`. -/
theorem mu_le_two_pi_add (mu pi : ℝ) (hmu : 0 ≤ mu) (hpi : 0 ≤ pi) :
    mu ≤ 2 * pi + 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2 := by
  have h1 := Real.sq_sqrt hmu
  have h2 := Real.sq_sqrt hpi
  nlinarith [sq_nonneg (Real.sqrt mu - 2 * Real.sqrt pi)]

/-- `x e^{-Tx} ≤ 1/(eT)` for `T > 0`. -/
theorem mul_exp_neg_le (T x : ℝ) (hT : 0 < T) (_hx : 0 ≤ x) :
    x * Real.exp (-(T * x)) ≤ 1 / (Real.exp 1 * T) := by
  have h := Real.add_one_le_exp (T * x - 1)
  have h2 : T * x ≤ Real.exp (T * x - 1) := by linarith
  have h3 : Real.exp (T * x - 1) = Real.exp (T * x) / Real.exp 1 := by
    rw [Real.exp_sub]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h4 : Real.exp 1 * (T * x) ≤ Real.exp (T * x) := by
    rw [h3] at h2; rw [le_div_iff₀ he] at h2; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

/-- `(1-q)^N ≤ e^{-Nq}` for `q ≤ 1`. -/
theorem one_sub_pow_le_exp (q : ℝ) (N : ℕ) (hq : q ≤ 1) :
    (1 - q) ^ N ≤ Real.exp (-(N * q)) := by
  have h0 : 0 ≤ 1 - q := by linarith
  have h1 : 1 - q ≤ Real.exp (-q) := by
    have := Real.add_one_le_exp (-q); linarith
  calc (1 - q) ^ N ≤ (Real.exp (-q)) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-(N * q)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `(1-2c)^{p/2} ≤ e^{-cp}` for `0 ≤ 2c ≤ 1`, `p ≥ 0`. -/
theorem one_sub_two_mul_rpow_le_exp (c p : ℝ) (_hc : 0 ≤ 2 * c) (hc1 : 2 * c ≤ 1) (hp : 0 ≤ p) :
    (1 - 2 * c) ^ (p / 2) ≤ Real.exp (-(c * p)) := by
  have h0 : 0 ≤ 1 - 2 * c := by linarith
  have h1 : 1 - 2 * c ≤ Real.exp (-(2 * c)) := by
    have := Real.add_one_le_exp (-(2 * c)); linarith
  calc (1 - 2 * c) ^ (p / 2) ≤ (Real.exp (-(2 * c))) ^ (p / 2) :=
        Real.rpow_le_rpow h0 h1 (by linarith)
    _ = Real.exp (-(c * p)) := by rw [← Real.exp_mul]; ring_nf

/-- Pointwise window estimate: `(|u| - √(mean_{j∈J} |v_j|²))² ≤ mean_{j∈J} |v_j - u|²`
for a window `J` of cardinality `m > 0`. -/
theorem sq_abs_sub_le (m : ℕ) (J : Finset ℕ) (hJ : J.card = m) (hm : 0 < m)
    (v : ℕ → ℂ) (u : ℂ) :
    (‖u‖ - Real.sqrt ((∑ j ∈ J, ‖v j‖ ^ 2) / m)) ^ 2 ≤ (∑ j ∈ J, ‖v j - u‖ ^ 2) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set a := Real.sqrt ((∑ j ∈ J, ‖v j‖ ^ 2) / m) with ha
  have ha2 : a ^ 2 = (∑ j ∈ J, ‖v j‖ ^ 2) / m :=
    Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  -- |sum v| ≤ m a
  have hsum : ‖∑ j ∈ J, v j‖ ≤ m * a := by
    have h1 : ‖∑ j ∈ J, v j‖ ≤ ∑ j ∈ J, ‖v j‖ := norm_sum_le _ _
    have h2 : (∑ j ∈ J, ‖v j‖) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, ‖v j‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hJ] at h2
    have h3 : (∑ j ∈ J, ‖v j‖) ^ 2 ≤ (m * a) ^ 2 := by
      rw [mul_pow, ha2]; field_simp; linarith
    have := abs_le_of_sq_le_sq' h3 (by positivity)
    linarith [this.2]
  have hexp : ∑ j ∈ J, ‖v j - u‖ ^ 2
      = ∑ j ∈ J, ‖v j‖ ^ 2 - 2 * (((starRingEnd ℂ) u) * ∑ j ∈ J, v j).re + m * ‖u‖ ^ 2 := by
    have : ∀ j, ‖v j - u‖ ^ 2 = ‖v j‖ ^ 2 - 2 * (((starRingEnd ℂ) u) * v j).re + ‖u‖ ^ 2 := by
      intro j
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hJ,
      ← Complex.re_sum, ← Finset.mul_sum]
    simp
  have hre : (((starRingEnd ℂ) u) * ∑ j ∈ J, v j).re ≤ ‖u‖ * (m * a) := by
    calc _ ≤ ‖((starRingEnd ℂ) u) * ∑ j ∈ J, v j‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖∑ j ∈ J, v j‖ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  rw [hexp, le_div_iff₀ hmR]
  have : ∑ j ∈ J, ‖v j‖ ^ 2 = a ^ 2 * m := by rw [ha2]; field_simp
  rw [this]
  nlinarith

/-- Vector form of `sq_abs_sub_le`: `μ_z = |u_z|²`, `π_z = (1/m) Σ_{j∈J} |v_j z|²`. -/
theorem sum_sq_sqrt_sub_le {Z : Type*} [Fintype Z] (m : ℕ) (J : Finset ℕ) (hJ : J.card = m)
    (hm : 0 < m) (v : ℕ → Z → ℂ) (u : Z → ℂ) :
    ∑ z, (Real.sqrt (‖u z‖ ^ 2) - Real.sqrt ((∑ j ∈ J, ‖v j z‖ ^ 2) / m)) ^ 2
      ≤ (∑ j ∈ J, ∑ z, ‖v j z - u z‖ ^ 2) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc _ ≤ ∑ z, (∑ j ∈ J, ‖v j z - u z‖ ^ 2) / m := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Real.sqrt_sq (norm_nonneg _)]
        exact sq_abs_sub_le m J hJ hm (fun j => v j z) (u z)
    _ = _ := by rw [← Finset.sum_div, Finset.sum_comm]

/-- Window arithmetic for `s = ⌊p/2⌋+1`, `m = p-s+1`: `s ≤ p`, `m > 0` and `p ≤ 2m`. -/
theorem window_arith (p : ℕ) (hp : 1 ≤ p) :
    (p / 2 + 1 ≤ p) ∧ 0 < p - (p / 2 + 1) + 1 ∧ p ≤ 2 * (p - (p / 2 + 1) + 1) := by
  omega

/-- Geometric average over the window `[⌊p/2⌋+1, p]`: `(1/m) ∑_j γ^j ≤ γ^{p/2}` for `γ ∈ [0,1]`. -/
theorem window_geom_sum (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (p : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.Icc (p / 2 + 1) p, γ ^ j) / ((p - (p / 2 + 1) + 1 : ℕ) : ℝ)
      ≤ γ ^ ((p : ℝ) / 2) := by
  have hcard : (Finset.Icc (p / 2 + 1) p).card = p - (p / 2 + 1) + 1 := by simp; omega
  have hm : (0 : ℝ) < ((p - (p / 2 + 1) + 1 : ℕ) : ℝ) := by
    have := (window_arith p hp).2.1; exact_mod_cast this
  rw [div_le_iff₀ hm, ← hcard]
  have : ∀ j ∈ Finset.Icc (p / 2 + 1) p, γ ^ j ≤ γ ^ ((p : ℝ) / 2) := by
    intro j hj
    have hj' : (p : ℝ) / 2 ≤ j := by
      have := (Finset.mem_Icc.1 hj).1
      have : p ≤ 2 * j := by omega
      have : (p : ℝ) ≤ 2 * j := by exact_mod_cast this
      linarith
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by positivity) hj'
  calc _ ≤ ∑ j ∈ Finset.Icc (p / 2 + 1) p, γ ^ ((p : ℝ) / 2) := Finset.sum_le_sum this
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Elementary
end ASQCI
