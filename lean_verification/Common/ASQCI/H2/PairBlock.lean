import Mathlib

/-!
# H2 chain: the isolated pair block (Appendix C.2)

The 2x2 block `[[E_B, J], [J, E_A]]` in the basis `{|B²⟩, |A²⟩}`, its ground state `η(θ_g)`, the
energy landscape `Ē - δ cos 2θ - J sin 2θ`, the antibonding probability `q = sin² θ_g`, and the
seed angle `θ_s` with its gradient `G_s`.
-/

namespace ASQCI
namespace H2Pair

open Real

/-- Pair block `[[E_B,J],[J,E_A]]` in basis `{|B²⟩,|A²⟩}`. -/
noncomputable def hpair (EB EA J : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![EB, J; J, EA]

/-- `η(θ) = cos θ |B²⟩ - sin θ |A²⟩`. -/
noncomputable def eta (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, -Real.sin θ]

/-- δ = (E_A - E_B)/2. -/
noncomputable def dl (EB EA : ℝ) : ℝ := (EA - EB) / 2
/-- Ω = √(δ²+J²). -/
noncomputable def Om (EB EA J : ℝ) : ℝ := Real.sqrt (dl EB EA ^ 2 + J ^ 2)
/-- θ_g = ½ arctan(J/δ). -/
noncomputable def thg (EB EA J : ℝ) : ℝ := Real.arctan (J / dl EB EA) / 2
/-- ⟨η(θ)|h_pair|η(θ)⟩. -/
noncomputable def energy (EB EA J θ : ℝ) : ℝ := (eta θ) ⬝ᵥ ((hpair EB EA J).mulVec (eta θ))

section
variable {EB EA J : ℝ}

lemma Om_pos (hJ : 0 < J) : 0 < Om EB EA J := by
  unfold Om; apply Real.sqrt_pos.2; positivity

lemma cos_two_thg (hJ : 0 < J) (hd : 0 < dl EB EA) :
    Real.cos (2 * thg EB EA J) = dl EB EA / Om EB EA J := by
  have : 2 * thg EB EA J = Real.arctan (J / dl EB EA) := by unfold thg; ring
  rw [this, Real.cos_arctan]
  unfold Om
  have h1 : 1 + (J / dl EB EA) ^ 2 = (dl EB EA ^ 2 + J ^ 2) / dl EB EA ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  have : 0 < Real.sqrt (dl EB EA ^ 2 + J ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

lemma sin_two_thg (hJ : 0 < J) (hd : 0 < dl EB EA) :
    Real.sin (2 * thg EB EA J) = J / Om EB EA J := by
  have : 2 * thg EB EA J = Real.arctan (J / dl EB EA) := by unfold thg; ring
  rw [this, Real.sin_arctan]
  unfold Om
  have h1 : 1 + (J / dl EB EA) ^ 2 = (dl EB EA ^ 2 + J ^ 2) / dl EB EA ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  have : 0 < Real.sqrt (dl EB EA ^ 2 + J ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

lemma Om_sq : Om EB EA J ^ 2 = dl EB EA ^ 2 + J ^ 2 := by
  unfold Om; rw [Real.sq_sqrt (by positivity)]

/-- Energy of `η(θ)`: `Ē - δ cos 2θ - J sin 2θ`. -/
lemma energy_eq (θ : ℝ) :
    energy EB EA J θ = (EA + EB) / 2 - dl EB EA * Real.cos (2 * θ) - J * Real.sin (2 * θ) := by
  unfold energy eta hpair dl
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination EA * Real.sin_sq_add_cos_sq θ

/-- Energy above ground `E_0 = Ē - Ω` equals `2Ω sin²(θ-θ_g)`. -/
theorem energy_above_ground (hJ : 0 < J) (hd : 0 < dl EB EA) (θ : ℝ) :
    energy EB EA J θ - ((EA + EB) / 2 - Om EB EA J)
      = 2 * Om EB EA J * Real.sin (θ - thg EB EA J) ^ 2 := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hc := cos_two_thg hJ hd
  have hs := sin_two_thg hJ hd
  rw [energy_eq]
  have e1 : dl EB EA = Om EB EA J * Real.cos (2 * thg EB EA J) := by rw [hc]; field_simp
  have e2 : J = Om EB EA J * Real.sin (2 * thg EB EA J) := by rw [hs]; field_simp
  have : Real.sin (θ - thg EB EA J) ^ 2 = (1 - Real.cos (2 * (θ - thg EB EA J))) / 2 := by
    rw [Real.sin_sq_eq_half_sub]; ring
  rw [this]
  have h2 : Real.cos (2 * (θ - thg EB EA J)) =
      Real.cos (2 * θ) * Real.cos (2 * thg EB EA J) + Real.sin (2 * θ) * Real.sin (2 * thg EB EA J) := by
    rw [show 2 * (θ - thg EB EA J) = 2 * θ - 2 * thg EB EA J by ring, Real.cos_sub]
  rw [h2]
  linear_combination (-Real.cos (2 * θ)) * e1 + (-Real.sin (2 * θ)) * e2

/-- Gradient `dE/dθ = 2Ω sin 2(θ-θ_g)`. -/
theorem energy_deriv (hJ : 0 < J) (hd : 0 < dl EB EA) (θ : ℝ) :
    HasDerivAt (energy EB EA J) (2 * Om EB EA J * Real.sin (2 * (θ - thg EB EA J))) θ := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hc := cos_two_thg hJ hd
  have hs := sin_two_thg hJ hd
  have e1 : dl EB EA = Om EB EA J * Real.cos (2 * thg EB EA J) := by rw [hc]; field_simp
  have e2 : J = Om EB EA J * Real.sin (2 * thg EB EA J) := by rw [hs]; field_simp
  have hf : energy EB EA J = fun θ => (EA + EB) / 2 - dl EB EA * Real.cos (2 * θ) - J * Real.sin (2 * θ) :=
    funext energy_eq
  rw [hf]
  have h1 : HasDerivAt (fun θ : ℝ => Real.cos (2 * θ)) (-Real.sin (2 * θ) * 2) θ := by
    simpa using ((hasDerivAt_id θ).const_mul 2).cos
  have h2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (Real.cos (2 * θ) * 2) θ := by
    simpa using ((hasDerivAt_id θ).const_mul 2).sin
  have := (((hasDerivAt_const θ ((EA + EB) / 2)).sub (h1.const_mul (dl EB EA))).sub (h2.const_mul J))
  convert this using 1
  rw [show 2 * (θ - thg EB EA J) = 2 * θ - 2 * thg EB EA J by ring, Real.sin_sub]
  linear_combination (-2 * Real.sin (2 * θ)) * e1 + (2 * Real.cos (2 * θ)) * e2

/-- `η(θ_g)` is an eigenvector of `h_pair` with eigenvalue `Ē - Ω`. -/
theorem eta_thg_eigen (hJ : 0 < J) (hd : 0 < dl EB EA) :
    (hpair EB EA J).mulVec (eta (thg EB EA J)) = ((EA + EB) / 2 - Om EB EA J) • eta (thg EB EA J) := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have hc := cos_two_thg hJ hd
  have hs := sin_two_thg hJ hd
  have e1 : dl EB EA = Om EB EA J * Real.cos (2 * thg EB EA J) := by rw [hc]; field_simp
  have e2 : J = Om EB EA J * Real.sin (2 * thg EB EA J) := by rw [hs]; field_simp
  have c2 := Real.cos_two_mul (thg EB EA J)
  have s2 := Real.sin_two_mul (thg EB EA J)
  have pyth := Real.sin_sq_add_cos_sq (thg EB EA J)
  unfold dl at e1
  set x := Real.cos (thg EB EA J)
  set y := Real.sin (thg EB EA J)
  set Ω := Om EB EA J
  ext i; fin_cases i
  · simp [eta, hpair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-x) * e1 + (-y) * e2 + (-Ω * x) * c2 + (-Ω * y) * s2 + (-2 * Ω * x) * pyth
  · simp [eta, hpair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination x * e2 + (-y) * e1 + (Ω * x) * s2 + (-Ω * y) * c2

/-- `q = sin² θ_g = (1 - δ/Ω)/2 ∈ (0,1/2)`. -/
theorem q_formula (hJ : 0 < J) (hd : 0 < dl EB EA) :
    Real.sin (thg EB EA J) ^ 2 = (1 - dl EB EA / Om EB EA J) / 2 := by
  rw [Real.sin_sq_eq_half_sub, cos_two_thg hJ hd]; ring

theorem q_mem (hJ : 0 < J) (hd : 0 < dl EB EA) :
    0 < Real.sin (thg EB EA J) ^ 2 ∧ Real.sin (thg EB EA J) ^ 2 < 1 / 2 := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  rw [q_formula hJ hd]
  have h1 : 0 < dl EB EA / Om EB EA J := by positivity
  have h2 : dl EB EA / Om EB EA J < 1 := by
    rw [div_lt_one hO]
    have := Om_sq (EB := EB) (EA := EA) (J := J)
    nlinarith [Real.sqrt_nonneg (dl EB EA ^ 2 + J ^ 2), Real.sq_sqrt (show 0 ≤ dl EB EA ^ 2 + J ^ 2 by positivity), Real.sqrt_lt_sqrt (sq_nonneg (dl EB EA)) (show dl EB EA ^ 2 < dl EB EA ^ 2 + J ^ 2 by nlinarith), Real.sqrt_sq hd.le]
  constructor <;> linarith


/-- Seed angle `θ_s = π/4 + 2θ_g - 10⁻²`. -/
noncomputable def ths (EB EA J : ℝ) : ℝ := Real.pi / 4 + 2 * thg EB EA J - 1 / 100

lemma thg_lt (_hJ : 0 < J) (_hd : 0 < dl EB EA) : thg EB EA J < Real.pi / 4 := by
  unfold thg
  have := Real.arctan_lt_pi_div_two (J / dl EB EA)
  linarith

/-- `s = sin² θ_s > 1/2` (needs only `θ_g > 1/200`; the paper's `θ_g ≈ 0.279334` satisfies it). -/
theorem seed_s (hJ : 0 < J) (hd : 0 < dl EB EA) (hg : 1 / 200 < thg EB EA J) :
    1 / 2 < Real.sin (ths EB EA J) ^ 2 := by
  have h1 := thg_lt hJ hd
  rw [Real.sin_sq_eq_half_sub]
  have : Real.cos (2 * ths EB EA J) = - Real.sin (4 * thg EB EA J - 1 / 50) := by
    rw [show 2 * ths EB EA J = (4 * thg EB EA J - 1 / 50) + Real.pi / 2 by unfold ths; ring,
      Real.cos_add_pi_div_two]
  rw [this]
  have : 0 < Real.sin (4 * thg EB EA J - 1 / 50) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_gt_three]
  linarith

/-- `G_s = 2Ω sin[2(θ_s-θ_g)] > 2δ` (needs only `θ_g > 1/200`). -/
theorem seed_G (hJ : 0 < J) (hd : 0 < dl EB EA) (hg : 1 / 200 < thg EB EA J) :
    2 * dl EB EA < 2 * Om EB EA J * Real.sin (2 * (ths EB EA J - thg EB EA J)) := by
  have h1 := thg_lt hJ hd
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  have e : 2 * (ths EB EA J - thg EB EA J) = (2 * thg EB EA J - 1 / 50) + Real.pi / 2 := by
    unfold ths; ring
  rw [e, Real.sin_add_pi_div_two]
  have hc := cos_two_thg hJ hd
  have key : Real.cos (2 * thg EB EA J) < Real.cos (2 * thg EB EA J - 1 / 50) := by
    rw [← sub_pos, Real.cos_sub_cos]
    have a : 0 < Real.sin ((2 * thg EB EA J - 1 / 50 + 2 * thg EB EA J) / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_gt_three]
    have b : Real.sin ((2 * thg EB EA J - 1 / 50 - 2 * thg EB EA J) / 2) < 0 := by
      have : (2 * thg EB EA J - 1 / 50 - 2 * thg EB EA J) / 2 = -(1/100) := by ring
      rw [this, Real.sin_neg]
      have := Real.sin_pos_of_pos_of_lt_pi (x := 1/100) (by norm_num) (by linarith [Real.pi_gt_three])
      linarith
    nlinarith
  rw [hc] at key
  have : dl EB EA = Om EB EA J * (dl EB EA / Om EB EA J) := by field_simp
  nlinarith

end
end H2Pair
end ASQCI
