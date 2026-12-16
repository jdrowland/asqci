import ASQCI.H2C.JW
import ASQCI.H2C.Basic
import ASQCI.H2C.ReferenceSpectrum
import ASQCI.H2.PairBlock

/-!
# Non-vacuity of `prop2_closed`

The hypotheses of `prop2_closed` are jointly satisfiable, for every `m ≥ 2`:

* `toy_H2Chem`: a *toy* one-molecule Hamiltonian `toyh` satisfies `H2Chem` (pair block `[[0,1],[1,2]]`
  on `{B², A²}`, i.e. `E_B = 0, E_A = 2, J = 1, θ_g = π/8`; every other occupation diagonal at `10`;
  `ζ = 0`, `Δ_loc = 2`, `w = 11`). This is NOT STO-3G: it only shows `H2Chem` is not contradictory.
* `exists_run`: for every `P : Setting (Cfg m)` (`m ≥ 1`) there is a run of Algorithm 2 with the full
  generalized singles/doubles pool from `psiInit`, `C 0 = 1`, and `GlobalOpt` (global minimizers exist
  because `e^{tA}` is `2π`-periodic for `A³ = -A`, `ev_formula`, so the energy lives on a compact torus).
* `exists_shotModel`: the noiseless shot model exists.
* `prop2_hypotheses_satisfiable`: the combination, with the `V`-hypothesis at `Vn ≡ 0`
  (`P.H = H0 h + c·1` exactly, from `exists_setting_H0`).
-/

-- without this, `CompleteSpace (Op Z)` times out in typeclass synthesis (default 20000 heartbeats)
set_option synthInstance.maxHeartbeats 400000

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace NonVac


lemma B2_ne_A2 : B2 ≠ A2 := by
  intro h; have := congrFun h ((0 : Fin 2), (0 : Fin 2)); simp [B2, A2] at this

open Classical in
/-- toy one-molecule Hamiltonian: pair block `[[0,1],[1,2]]` on `{B²,A²}`, `10` on all other
occupations (diagonal) -/
noncomputable def toyh : Matrix (Orb → Bool) (Orb → Bool) ℂ := fun y x =>
  if y = x then (if y = B2 then 0 else if y = A2 then 2 else 10)
  else if (y = A2 ∧ x = B2) ∨ (y = B2 ∧ x = A2) then 1 else 0

lemma toyh_mulVec (v : EuclideanSpace ℂ (Orb → Bool)) (y : Orb → Bool) :
    (Matrix.toEuclideanLin toyh v) y = 10 * v y + (if y = B2 then v A2 - 10 * v B2 else 0)
      + (if y = A2 then v B2 - 8 * v A2 else 0) := by
  classical
  have hne := B2_ne_A2
  rw [toEuclideanLin_apply'']
  simp only [Matrix.mulVec, dotProduct]
  by_cases hB : y = B2
  · subst hB
    simp only [toyh, ite_true, hne, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_eq_single A2]
    · simp [hne]
    · intro x _ hx; simp [hx, eq_comm]
    · simp
  by_cases hA : y = A2
  · subst hA
    simp only [toyh, ite_true, hne.symm, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_eq_add A2 B2 hne.symm]
    · simp [hne, hne.symm]; ring
    · intro x _ hx; simp [hx.1, hx.2, eq_comm]
    · simp
    · simp
  · simp only [toyh, hB, hA, ite_false, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx.symm]
    · simp

lemma qf_toyh (v : EuclideanSpace ℂ (Orb → Bool)) :
    qf toyh v = 10 * ∑ y, ‖v y‖ ^ 2 - 10 * ‖v B2‖ ^ 2 - 8 * ‖v A2‖ ^ 2
      + 2 * (starRingEnd ℂ (v B2) * v A2).re := by
  classical
  have hne := B2_ne_A2
  unfold qf
  have h1 : inner ℂ v (Matrix.toEuclideanLin toyh v) = ∑ y, starRingEnd ℂ (v y) * (Matrix.toEuclideanLin toyh v) y := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h1]
  simp only [toyh_mulVec, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  show Complex.re (∑ x, _ + _ + _) = _
  have e1 : ∀ z : ℂ, (starRingEnd ℂ z * (10 * z)).re = 10 * ‖z‖ ^ 2 := by
    intro z; simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Complex.add_re, Complex.re_sum, e1]
  simp only [mul_sub, Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    Complex.mul_im, Complex.sq_norm, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat,
    Finset.mul_sum]
  ring

lemma toyh_herm : toyh.IsHermitian := by
  classical
  refine Matrix.IsHermitian.ext fun i j => ?_
  by_cases hij : j = i
  · subst hij; simp only [toyh, ite_true]; split_ifs <;> simp
  · have : ¬ i = j := fun h => hij h.symm
    simp only [toyh, hij, this, ite_false]
    by_cases h1 : (j = A2 ∧ i = B2) ∨ (j = B2 ∧ i = A2)
    · have h2 : (i = A2 ∧ j = B2) ∨ (i = B2 ∧ j = A2) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((i = A2 ∧ j = B2) ∨ (i = B2 ∧ j = A2)) := by tauto
      simp [h1, h2]

lemma nLoc_B2_A2 (σ : Fin 2) : nLoc A2 σ = nLoc B2 σ := by
  fin_cases σ <;> decide

lemma toyh_conserve : ∀ y x, toyh y x ≠ 0 → nLoc y 0 = nLoc x 0 ∧ nLoc y 1 = nLoc x 1 := by
  classical
  intro y x hyx
  by_cases hxy : y = x
  · subst hxy; exact ⟨rfl, rfl⟩
  · have h1 : (y = A2 ∧ x = B2) ∨ (y = B2 ∧ x = A2) := by
      by_contra hn
      apply hyx; simp [toyh, hxy, hn]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨nLoc_B2_A2 0, nLoc_B2_A2 1⟩
    · exact ⟨(nLoc_B2_A2 0).symm, (nLoc_B2_A2 1).symm⟩

lemma etaLoc_apply (θ : ℝ) (y : Orb → Bool) :
    etaLoc θ y = if y = B2 then (Real.cos θ : ℂ) else if y = A2 then (-(Real.sin θ) : ℂ) else 0 := by
  classical
  have hne := B2_ne_A2
  by_cases h1 : y = B2
  · subst h1; simp [etaLoc, hne]
  by_cases h2 : y = A2
  · subst h2; simp [etaLoc, hne.symm]
  · simp [etaLoc, h1, h2]

lemma inner_etaLoc (θ : ℝ) (v : EuclideanSpace ℂ (Orb → Bool)) :
    inner ℂ (etaLoc θ) v = (Real.cos θ : ℂ) * v B2 - (Real.sin θ : ℂ) * v A2 := by
  classical
  have hne := B2_ne_A2
  simp only [PiLp.inner_apply, etaLoc_apply]
  rw [Finset.sum_eq_add B2 A2 hne]
  · simp [hne.symm, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · intro x _ hx; simp [hx.1, hx.2]
  · simp
  · simp

lemma sum_norm_sq_etaLoc (θ : ℝ) : ∑ y, ‖etaLoc θ y‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  classical
  have hne := B2_ne_A2
  simp only [etaLoc_apply]
  rw [Finset.sum_eq_add B2 A2 hne]
  · simp [hne.symm, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · intro x _ hx; simp [hx.1, hx.2]
  · simp
  · simp

lemma thg_toy : H2Pair.thg 0 2 1 = Real.pi / 8 := by
  unfold H2Pair.thg H2Pair.dl
  norm_num [Real.arctan_one]; ring

/-- trigonometric facts at `π/8` -/
lemma trig8 : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 ∧
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 ∧
    Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sqrt 2 / 4 := by
  have h2 : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]; exact Real.cos_pi_div_four
  have h3 : Real.sin (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]; exact Real.sin_pi_div_four
  have hc := Real.cos_sq (Real.pi / 8)
  rw [h2] at hc
  have hs := Real.sin_sq_add_cos_sq (Real.pi / 8)
  rw [Real.sin_two_mul] at h3
  refine ⟨by rw [hc]; ring, by nlinarith, by linarith⟩

lemma key_alg (a1 a2 b1 b2 c s r R : ℝ) (hc : c ^ 2 = (2 + r) / 4) (hs : s ^ 2 = (2 - r) / 4)
    (hcs : c * s = r / 4) (hr : r ^ 2 = 2) (h1 : 1 ≤ r) (h2 : r ≤ 2) (hR : 0 ≤ R) :
    2 * ((R + (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2)) - ((c * a1 - s * b1) ^ 2 + (c * a2 - s * b2) ^ 2))
      ≤ 10 * R + 2 * (b1 ^ 2 + b2 ^ 2) + 2 * (a1 * b1 + a2 * b2)
          - (1 - r) * (R + (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2)) ∧
    10 * R + 2 * (b1 ^ 2 + b2 ^ 2) + 2 * (a1 * b1 + a2 * b2)
          - (1 - r) * (R + (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2))
      ≤ 11 * (R + (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2)) := by
  set A := a1 ^ 2 + a2 ^ 2 with hA
  set B := b1 ^ 2 + b2 ^ 2 with hB
  set D := a1 * b1 + a2 * b2 with hD
  set X := (c * a1 - s * b1) ^ 2 + (c * a2 - s * b2) ^ 2 with hX
  set Y := (s * a1 + c * b1) ^ 2 + (s * a2 + c * b2) ^ 2 with hY
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; ring
  have hXY : X + Y = A + B := by
    simp only [hX, hY, hA, hB]
    linear_combination (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) * hcs1
  have hF : 2 * B + 2 * D - (1 - r) * (A + B) = 2 * r * Y := by
    simp only [hY, hA, hB, hD]
    linear_combination (-2 * r * (a1 ^ 2 + a2 ^ 2)) * hs + (1 / 2) * (a1 ^ 2 + a2 ^ 2) * hr
      + (-2 * r * (b1 ^ 2 + b2 ^ 2)) * hc + (-1 / 2) * (b1 ^ 2 + b2 ^ 2) * hr
      + (-4 * r * (a1 * b1 + a2 * b2)) * hcs - (a1 * b1 + a2 * b2) * hr
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hq : 10 * R + 2 * B + 2 * D - (1 - r) * (R + A + B) = (9 + r) * R + 2 * r * Y := by
    rw [← hF]; ring
  rw [hq]
  constructor
  · nlinarith [mul_nonneg hR (by linarith : (0:ℝ) ≤ 7 + r), mul_nonneg hY0 (by linarith : (0:ℝ) ≤ r - 1)]
  · nlinarith [mul_nonneg hR (by linarith : (0:ℝ) ≤ 2 - r), mul_nonneg hY0 (by linarith : (0:ℝ) ≤ 11 - 2 * r)]

lemma toy_nsub : toyh - ((0 : ℝ) : ℂ) • nMinus2 = toyh := by simp

/-- the quadratic-form data of `toyh` in the variables `a = v(B²)`, `b = v(A²)`, `R = rest` -/
lemma toy_bounds (v : EuclideanSpace ℂ (Orb → Bool)) :
    2 * (‖v‖ ^ 2 - ‖inner ℂ (etaLoc (H2Pair.thg 0 2 1)) v‖ ^ 2)
        ≤ qf toyh v - (1 - Real.sqrt 2) * ‖v‖ ^ 2 ∧
      qf toyh v - (1 - Real.sqrt 2) * ‖v‖ ^ 2 ≤ 11 * ‖v‖ ^ 2 := by
  classical
  have hne := B2_ne_A2
  obtain ⟨hc, hs, hcs⟩ := trig8
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith
  rw [thg_toy, inner_etaLoc, qf_toyh, EuclideanSpace.norm_sq_eq]
  set N := ∑ y, ‖v y‖ ^ 2 with hN
  set a := v B2 with ha
  set b := v A2 with hb
  have hsub : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ N := by
    rw [hN, ← Finset.sum_pair hne (f := fun y => ‖v y‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  set R := N - (‖a‖ ^ 2 + ‖b‖ ^ 2) with hR
  have hR0 : 0 ≤ R := by linarith
  have hNR : N = R + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [hR]; ring
  have := key_alg a.re a.im b.re b.im (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8))
    (Real.sqrt 2) R hc hs hcs hr h1 h2 hR0
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hX : ‖(Real.cos (Real.pi / 8) : ℂ) * a - (Real.sin (Real.pi / 8) : ℂ) * b‖ ^ 2
      = (Real.cos (Real.pi / 8) * a.re - Real.sin (Real.pi / 8) * b.re) ^ 2
        + (Real.cos (Real.pi / 8) * a.im - Real.sin (Real.pi / 8) * b.im) ^ 2 := by
    rw [hn]; simp
  have hD : (starRingEnd ℂ a * b).re = a.re * b.re + a.im * b.im := by
    simp [Complex.mul_re]
  rw [hX, hD, hNR, hn a, hn b]
  rw [hn a, hn b] at hNR
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma qf_toyh_eta_gen (θ : ℝ) :
    qf toyh (etaLoc θ) = 2 * Real.sin θ ^ 2 - 2 * (Real.cos θ * Real.sin θ) := by
  rw [qf_toyh, sum_norm_sq_etaLoc]
  simp only [etaLoc_apply, ite_true, B2_ne_A2.symm, ite_false]
  have h1 : (starRingEnd ℂ ((Real.cos θ : ℝ) : ℂ) * (-((Real.sin θ : ℝ) : ℂ))).re
      = -(Real.cos θ * Real.sin θ) := by
    rw [Complex.conj_ofReal, mul_neg, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

lemma qf_toyh_eta : qf toyh (etaLoc (H2Pair.thg 0 2 1)) = 1 - Real.sqrt 2 := by
  obtain ⟨hc, hs, hcs⟩ := trig8
  rw [thg_toy, qf_toyh_eta_gen]
  nlinarith

/-- **the toy one-molecule inputs satisfy `H2Chem`**: pair block `[[0,1],[1,2]]` (`E_B = 0, E_A = 2,
J = 1`, so `δ = 1`, `θ_g = π/8`), every other occupation diagonal at `10`; `ζ = 0`;
`Δ_loc = 2`, `w = 11`. -/
theorem toy_H2Chem : H2Chem toyh 0 2 1 2 11 where
  herm := toyh_herm
  conserve := toyh_conserve
  blockB := by simp [toyh]
  blockA := by simp [toyh, B2_ne_A2.symm]
  blockJ := by simp [toyh, B2_ne_A2.symm]
  closed := by
    intro y hB hA
    simp [toyh, hB, hA]
  chempot := by
    refine ⟨0, 1 - Real.sqrt 2, ?_, ?_, ?_⟩
    · intro v
      rw [toy_nsub]
      have := (toy_bounds v).1
      simpa using this
    · intro v
      rw [toy_nsub]
      have := (toy_bounds v).2
      simpa using this
    · rw [toy_nsub]; exact qf_toyh_eta
  J_pos := by norm_num
  dl_pos := by unfold H2Pair.dl; norm_num
  thg_gt := by
    rw [thg_toy]; nlinarith [Real.pi_gt_three]
  Dl_pos := by norm_num
  w_pos := by norm_num



section ev
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

section gen
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- closed form of `e^{tB}` for `B³ = -B` (generic normed `ℂ`-algebra) -/
lemma exp_formula (B : 𝔸) (hB3 : B * B * B = -B) (t : ℝ) :
    NormedSpace.exp (t • B) = 1 + ((Real.sin t : ℝ) : ℂ) • B + ((1 - Real.cos t : ℝ) : ℂ) • (B * B) := by
  set f : ℝ → 𝔸 := fun t => 1 + ((Real.sin t : ℝ) : ℂ) • B + ((1 - Real.cos t : ℝ) : ℂ) • (B * B) with hf
  have hfd : ∀ t, HasDerivAt f (((Real.cos t : ℝ) : ℂ) • B + ((Real.sin t : ℝ) : ℂ) • (B * B)) t := by
    intro t
    have h1 := (((Real.hasDerivAt_sin t).ofReal_comp).smul_const B).const_add (1 : 𝔸)
    have h2 := ((((Real.hasDerivAt_cos t).const_sub 1).ofReal_comp).smul_const (B * B))
    have := h1.add h2
    convert this using 1
    push_cast
    simp
  have hXd : ∀ t, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-B))) ((-B) * NormedSpace.exp (t • (-B))) t :=
    fun t => hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B) t
  have hF : ∀ t, HasDerivAt (fun u => f u * NormedSpace.exp (u • (-B))) 0 t := by
    intro t
    have := (hfd t).mul (hXd t)
    convert this using 1
    have h1 : f t * B = ((Real.cos t : ℝ) : ℂ) • B + ((Real.sin t : ℝ) : ℂ) • (B * B) := by
      have : f t * B = B + ((Real.sin t : ℝ) : ℂ) • (B * B)
          + ((1 - Real.cos t : ℝ) : ℂ) • (B * B * B) := by
        simp only [hf, add_mul, one_mul, smul_mul_assoc]
      rw [this, hB3]; push_cast; module
    have e : f t * (-B) = -(((Real.cos t : ℝ) : ℂ) • B + ((Real.sin t : ℝ) : ℂ) • (B * B)) := by
      rw [mul_neg, h1]
    rw [show f t * (-B * NormedSpace.exp (t • -B)) = (f t * (-B)) * NormedSpace.exp (t • -B) from
      (mul_assoc _ _ _).symm, e, neg_mul]
    simp
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t 0
  have h0 : f 0 = 1 := by simp [hf]
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, h0] at hconst
  have hc : Commute (t • B) (t • (-B)) := by
    simp [Commute, SemiconjBy]
  have hmul' : NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B) = 1 := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
    rw [← NormedSpace.exp_add_of_commute hc.symm]; simp
  calc NormedSpace.exp (t • B) = 1 * NormedSpace.exp (t • B) := (one_mul _).symm
    _ = (f t * NormedSpace.exp (t • (-B))) * NormedSpace.exp (t • B) := by rw [hconst]
    _ = f t * (NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B)) := mul_assoc _ _ _
    _ = f t := by rw [hmul']; simp

end gen

omit [DecidableEq Z] in
lemma ev_formula (B : Op Z) (hB : B ^ 3 = -B) (t : ℝ) :
    ev B t = 1 + ((Real.sin t : ℝ) : ℂ) • B + ((1 - Real.cos t : ℝ) : ℂ) • (B * B) :=
  exp_formula B (by rw [← hB]; noncomm_ring) t

omit [DecidableEq Z] in
lemma ev_periodic (B : Op Z) (hB : B ^ 3 = -B) : Function.Periodic (ev B) (2 * Real.pi) := by
  intro t
  rw [ev_formula B hB, ev_formula B hB, Real.sin_add_two_pi, Real.cos_add_two_pi]

omit [DecidableEq Z] in
lemma ev_continuous (B : Op Z) (hB : B ^ 3 = -B) : Continuous (ev B) := by
  have : ev B = fun t => 1 + ((Real.sin t : ℝ) : ℂ) • B + ((1 - Real.cos t : ℝ) : ℂ) • (B * B) :=
    funext (ev_formula B hB)
  rw [this]; fun_prop

/-- the ansatz depends on the angles only through the factors -/
lemma ansatz_congr (A A' : ℕ → Op Z) : ∀ (n : ℕ) (θ θ' : Fin n → ℝ),
    (∀ i : Fin n, ev (A (i.val + 1)) (θ i) = ev (A' (i.val + 1)) (θ' i)) →
    ansatz A n θ = ansatz A' n θ'
  | 0, _, _, _ => rfl
  | n + 1, θ, θ', h => by
    simp only [ansatz]
    rw [ansatz_congr A A' n (fun i => θ i.castSucc) (fun i => θ' i.castSucc)
      (fun i => h i.castSucc)]
    have := h (Fin.last n)
    simp only [Fin.val_last] at this
    rw [this]

lemma ansatz_continuous (A : ℕ → Op Z) : ∀ n : ℕ,
    (∀ i, 1 ≤ i → i ≤ n → A i ^ 3 = -A i) → Continuous (ansatz A n)
  | 0, _ => by simp [ansatz]; exact continuous_const
  | n + 1, hA => by
    simp only [ansatz]
    have h1 := ansatz_continuous A n (fun i h1 h2 => hA i h1 (by omega))
    have h2 := ev_continuous (A (n + 1)) (hA (n + 1) (by omega) le_rfl)
    exact (h2.comp (continuous_apply (Fin.last n))).mul
      (h1.comp (continuous_pi fun i => continuous_apply _))

lemma ansatz_unitary (A : ℕ → Op Z) : ∀ (n : ℕ) (θ : Fin n → ℝ),
    (∀ i, 1 ≤ i → i ≤ n → star (A i) = -A i) → ansatz A n θ ∈ unitary (Op Z)
  | 0, _, _ => by simp [ansatz]
  | n + 1, θ, hA => by
    simp only [ansatz]
    exact Submonoid.mul_mem _ (ev_unitary _ (hA (n + 1) (by omega) le_rfl) _)
      (ansatz_unitary A n _ (fun i h1 h2 => hA i h1 (by omega)))

end ev

section min
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]

omit [Nontrivial Z] in
lemma Ecirc_continuous (P : Setting Z) (ψ0 : EuclideanSpace ℂ Z) : Continuous (Ecirc P ψ0) := by
  unfold Ecirc qf
  have h1 : Continuous fun C : Op Z => C ψ0 := (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Z) ψ0).continuous
  have h2 : Continuous fun v : EuclideanSpace ℂ Z => RCLike.re (inner ℂ v (Matrix.toEuclideanLin P.H v)) := by
    apply RCLike.continuous_re.comp
    exact continuous_id.inner ((Matrix.toEuclideanLin P.H).continuous_of_finiteDimensional)
  exact h2.comp h1

omit [Nontrivial Z] in
/-- a global minimizer of the circuit energy exists (energy is continuous and `2π`-periodic in each angle) -/
lemma exists_min_ansatz (P : Setting Z) (ψ0 : EuclideanSpace ℂ Z) (A : ℕ → Op Z) (n : ℕ)
    (hA : ∀ i, 1 ≤ i → i ≤ n → A i ^ 3 = -A i) :
    ∃ θ : Fin n → ℝ, ∀ θ' : Fin n → ℝ, Ecirc P ψ0 (ansatz A n θ) ≤ Ecirc P ψ0 (ansatz A n θ') := by
  have hcont : Continuous fun θ : Fin n → ℝ => Ecirc P ψ0 (ansatz A n θ) :=
    (Ecirc_continuous P ψ0).comp (ansatz_continuous A n hA)
  have hK : IsCompact (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 2 * Real.pi)).Nonempty :=
    ⟨fun _ => 0, le_rfl, fun _ => by positivity⟩
  obtain ⟨θ0, hθ0, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨θ0, fun θ' => ?_⟩
  have hp : 0 < 2 * Real.pi := by positivity
  set θ'' : Fin n → ℝ := fun i => toIcoMod hp 0 (θ' i) with hθ''
  have hmem : θ'' ∈ Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 2 * Real.pi) := by
    constructor
    · intro i; have := toIcoMod_mem_Ico hp 0 (θ' i); simpa using this.1
    · intro i; have := toIcoMod_mem_Ico hp 0 (θ' i); simpa using this.2.le
  have heq : ansatz A n θ'' = ansatz A n θ' := by
    apply ansatz_congr
    intro i
    have hi : A (i.val + 1) ^ 3 = -A (i.val + 1) := hA _ (by omega) (by omega)
    simp only [hθ'']
    rw [toIcoMod]
    exact (ev_periodic _ hi).sub_zsmul_eq (toIcoDiv hp 0 (θ' i))
  have := hmin hmem
  simp only [Set.mem_ofPred_eq] at this
  rw [heq] at this
  exact this

end min

section run
variable {m : ℕ}

/-- partial data for a run of Algorithm 2 with `GlobalOpt`, valid for stages `< n` -/
structure Good (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (Λ : ℝ) (ψ0 : EuclideanSpace ℂ (Cfg m))
    (n : ℕ) (A C Copt : ℕ → Op (Cfg m)) : Prop where
  C0 : C 0 = 1
  mem : ∀ j, j < n → A (j + 1) ∈ pool m
  argmax : ∀ j, j < n → ∀ B ∈ pool m, |grad P B (C j ψ0)| ≤ |grad P (A (j + 1)) (C j ψ0)|
  copt : ∀ j, j < n → Copt (j + 1) ∈ unitary (Op (Cfg m))
  csucc : ∀ j, j < n → C (j + 1) = step P Λ ψ0 (C j) (A (j + 1)) (Copt (j + 1))
  gopt : ∀ j, j < n → ∃ θ : Fin (j + 1) → ℝ, Copt (j + 1) = ansatz A (j + 1) θ ∧
    ∀ θ' : Fin (j + 1) → ℝ, Ecirc P ψ0 (ansatz A (j + 1) θ) ≤ Ecirc P ψ0 (ansatz A (j + 1) θ')

lemma pool_nonempty (hm : 1 ≤ m) : (pool m).Nonempty :=
  ⟨_, gen_pairWord_mem_pool (⟨0, hm⟩ : Fin m)⟩

lemma good_extend (hm : 1 ≤ m) (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (Λ : ℝ)
    (ψ0 : EuclideanSpace ℂ (Cfg m)) (n : ℕ) (A C Copt : ℕ → Op (Cfg m))
    (h : Good P Λ ψ0 n A C Copt) : ∃ A' C' Copt', Good P Λ ψ0 (n + 1) A' C' Copt' := by
  classical
  obtain ⟨Anew, hAnew, hmax⟩ := Finset.exists_max_image (pool m)
    (fun B => |grad P B (C n ψ0)|) (pool_nonempty hm)
  set A' : ℕ → Op (Cfg m) := Function.update A (n + 1) Anew with hA'
  have hA'old : ∀ i, i ≤ n → A' i = A i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hA'new : A' (n + 1) = Anew := Function.update_self ..
  have hcube : ∀ i, 1 ≤ i → i ≤ n + 1 → A' i ^ 3 = -A' i := by
    intro i h1 h2
    have : A' i ∈ pool m := by
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · rw [hA'old i (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        exact h.mem k (by omega)
      · have : i = n + 1 := by omega
        subst this; rw [hA'new]; exact hAnew
    exact pool_cube this
  have hanti : ∀ i, 1 ≤ i → i ≤ n + 1 → star (A' i) = -A' i := by
    intro i h1 h2
    have : A' i ∈ pool m := by
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · rw [hA'old i (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        exact h.mem k (by omega)
      · have : i = n + 1 := by omega
        subst this; rw [hA'new]; exact hAnew
    exact (pool_antiherm this).1
  obtain ⟨θ, hθ⟩ := exists_min_ansatz P ψ0 A' (n + 1) hcube
  set Copt' : ℕ → Op (Cfg m) := Function.update Copt (n + 1) (ansatz A' (n + 1) θ) with hCopt'
  have hCopt'old : ∀ i, i ≤ n → Copt' i = Copt i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hCopt'new : Copt' (n + 1) = ansatz A' (n + 1) θ := Function.update_self ..
  set C' : ℕ → Op (Cfg m) := Function.update C (n + 1)
    (step P Λ ψ0 (C n) Anew (ansatz A' (n + 1) θ)) with hC'
  have hC'old : ∀ i, i ≤ n → C' i = C i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hC'new : C' (n + 1) = step P Λ ψ0 (C n) Anew (ansatz A' (n + 1) θ) := Function.update_self ..
  refine ⟨A', C', Copt', ?_⟩
  -- the ansatz at old stages is unchanged
  have hans : ∀ j, j ≤ n → ∀ θ : Fin j → ℝ, ansatz A' j θ = ansatz A j θ := by
    intro j hj θ
    apply ansatz_congr
    intro i
    rw [hA'old (i.val + 1) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC'old 0 (by omega)]; exact h.C0
  · intro j hj
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hA'old (j + 1) (by omega)]; exact h.mem j hlt
    · have : j = n := by omega
      subst this; rw [hA'new]; exact hAnew
  · intro j hj B hB
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hA'old (j + 1) (by omega), hC'old j (by omega)]; exact h.argmax j hlt B hB
    · have : j = n := by omega
      subst this
      rw [hA'new, hC'old j le_rfl]; exact hmax B hB
  · intro j hj
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hCopt'old (j + 1) (by omega)]; exact h.copt j hlt
    · have : j = n := by omega
      subst this
      rw [hCopt'new]; exact ansatz_unitary _ _ _ hanti
  · intro j hj
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hC'old (j + 1) (by omega), hC'old j (by omega), hA'old (j + 1) (by omega),
        hCopt'old (j + 1) (by omega)]
      exact h.csucc j hlt
    · have : j = n := by omega
      subst this
      rw [hC'new, hC'old j le_rfl, hA'new, hCopt'new]
  · intro j hj
    rcases Nat.lt_or_ge j n with hlt | hge
    · obtain ⟨θj, hθj, hminj⟩ := h.gopt j hlt
      refine ⟨θj, ?_, ?_⟩
      · rw [hCopt'old (j + 1) (by omega), hans (j + 1) (by omega)]; exact hθj
      · intro θ'
        rw [hans (j + 1) (by omega), hans (j + 1) (by omega)]; exact hminj θ'
    · have : j = n := by omega
      subst this
      exact ⟨θ, hCopt'new, hθ⟩

lemma good_exists (hm : 1 ≤ m) (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (Λ : ℝ)
    (ψ0 : EuclideanSpace ℂ (Cfg m)) (n : ℕ) :
    ∃ A C Copt : ℕ → Op (Cfg m), Good P Λ ψ0 n A C Copt := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun _ => 1, fun _ => 1, rfl, fun j hj => by omega, fun j hj => by omega,
      fun j hj => by omega, fun j hj => by omega, fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨A, C, Copt, h⟩ := ih
    exact good_extend hm P Λ ψ0 n A C Copt h

/-- **a run of Algorithm 2 with `GlobalOpt` exists** for every setting, with the generalized pool
and `C 0 = 1` -/
theorem exists_run (hm : 1 ≤ m) (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (EB EA J : ℝ) :
    ∃ R : Run P (pool m) P.width (psiInit EB EA J m) m, R.C 0 = 1 ∧ GlobalOpt R := by
  obtain ⟨A, C, Copt, h⟩ := good_exists hm P P.width (psiInit EB EA J m) m
  refine ⟨{ C := C, A := A, Copt := Copt
            pool_antiherm := fun B hB => (pool_antiherm hB).1
            pool_norm := fun B hB => (pool_antiherm hB).2
            Λ_ge := le_rfl
            ψ0_unit := norm_psiInit EB EA J m
            C0_unitary := by rw [h.C0]; exact one_mem _
            A_mem := h.mem
            A_argmax := h.argmax
            Copt_unitary := h.copt
            C_succ := h.csucc }, h.C0, ?_⟩
  intro j hj
  exact h.gopt j hj

end run

section shots
variable {m : ℕ}

/-- a noiseless shot model reading off `|⟨z|C_i ψ_0⟩|²` exists for every run -/
theorem exists_shotModel [Nontrivial (Cfg m)] {P : Setting (Cfg m)} {Λ : ℝ}
    {ψ0 : EuclideanSpace ℂ (Cfg m)} (R : Run P (pool m) Λ ψ0 m) :
    ∃ M : Shots.ShotModel (Cfg m) (Fin (m + 1)),
      (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val ψ0) z‖ ^ 2) ∧
      (∀ i : Fin (m + 1), M.P i none = 0) := by
  have hsum : ∀ i : Fin (m + 1), ∑ z : Cfg m, ‖(R.C i.val ψ0) z‖ ^ 2 = 1 := by
    intro i
    have h1 := R.state_unit (j := i.val) (by omega)
    have := EuclideanSpace.norm_sq_eq (R.C i.val ψ0)
    rw [h1] at this
    simpa using this.symm
  refine ⟨{ P := fun i o => match o with | none => 0 | some z => ‖(R.C i.val ψ0) z‖ ^ 2
            nonneg := ?_
            sum_one := ?_ }, fun i z => rfl, fun i => rfl⟩
  · intro i o; cases o <;> simp
  · intro inst i
    rw [Fintype.sum_option]
    have := hsum i
    simp only [zero_add]
    convert this

end shots


/-- `Cfg m` has two distinct paired configurations once `m ≥ 1` -/
theorem nontrivial_cfg (hm : 1 ≤ m) : Nontrivial (Cfg m) := by
  refine ⟨⟨zc (fun _ => false), zc (fun _ => true), fun h => ?_⟩⟩
  have := congrFun (congrArg Subtype.val h) ((⟨0, hm⟩ : Fin m), ((0 : Fin 2), (0 : Fin 2)))
  simp [zc, pairedOcc] at this

/-- **Non-vacuity of `prop2_closed`.** There are one-molecule inputs satisfying `H2Chem` such that
for every `m ≥ 2` there exist a chain Hamiltonian `P` with `P.H = H0 h + c·1` (so the hypothesis
`‖V‖ ≤ Vn m d` holds with `Vn ≡ 0`, which satisfies `hV`, `hVn`), a run `R` of Algorithm 2 with the
generalized singles/doubles pool from `psiInit` with `R.C 0 = 1` and `GlobalOpt R`, and a noiseless
shot model for `C_0, …, C_m`. -/
theorem prop2_hypotheses_satisfiable :
    ∃ (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (EB EA J Dl w : ℝ), H2Chem h EB EA J Dl w ∧
      ∀ m : ℕ, 2 ≤ m → ∀ [Nontrivial (Cfg m)], ∃ (P : Setting (Cfg m)) (c : ℝ),
        (∀ v : EuclideanSpace ℂ (Cfg m),
          ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖
            ≤ (fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) m 0 * ‖v‖) ∧
        ∃ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 ∧ GlobalOpt R ∧
          ∃ M : Shots.ShotModel (Cfg m) (Fin (m + 1)),
            (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) ∧
            (∀ i : Fin (m + 1), M.P i none = 0) := by
  refine ⟨toyh, 0, 2, 1, 2, 11, toy_H2Chem, ?_⟩
  intro m hm _
  obtain ⟨P, hPH, -⟩ := exists_setting_H0 (m := m) toy_H2Chem (0 : ℝ)
  refine ⟨P, 0, ?_, ?_⟩
  · intro v
    have : P.H - H0 toyh - ((0 : ℝ) : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) = 0 := by
      rw [hPH]; simp
    rw [this]; simp
  · obtain ⟨R, hC0, hG⟩ := exists_run (m := m) (by omega) P 0 2 1
    obtain ⟨M, hM1, hM2⟩ := exists_shotModel R
    exact ⟨_, R, hC0, hG, M, hM1, hM2⟩

end NonVac
end H2C
end ASQCI
