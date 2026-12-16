import ASQCI.H2C.Mol.Overlap

/-!
# Löwdin orthogonalization is a small perturbation of the identity

A spectral estimate for `S^{-1/2} - 1` in terms of `‖S - 1‖` (`invSqrt_close`), applied to the overlap matrix of the
fragment orbitals (`invSqrt_ovl_close`).
-/
open scoped Matrix.Norms.L2Operator
open Real
namespace ASQCI.H2C.Mol

theorem scalar_bd {t ε : ℝ} (hε : ε ≤ 1/2) (ht : |t - 1| ≤ ε) :
    ‖t ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ε := by
  have h1 := abs_le.1 ht
  have htp : 0 < t := by linarith
  have hs : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by
    rw [Real.rpow_neg htp.le, Real.sqrt_eq_rpow]
  rw [hs, Real.norm_eq_abs]
  set s := √t with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 htp
  have hss : s * s = t := Real.mul_self_sqrt htp.le
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans ht
  have hs1 : 7/10 ≤ s := by nlinarith
  have e : s⁻¹ - 1 = (1 - s) / s := by field_simp
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hs0]
    nlinarith [mul_nonneg hε0 (sub_nonneg.2 hs1)]
  · rw [div_le_iff₀ hs0]
    nlinarith [mul_nonneg hε0 (sub_nonneg.2 hs1)]

theorem opn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin A v‖ ≤ c * ‖v‖ := by
  constructor
  · intro h v
    exact (Matrix.l2_opNorm_mulVec A v).trans (by gcongr)
  · intro h
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hc (fun v => by simpa using h v)


theorem invSqrt_close {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : S.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2)
    (h : ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin (S - 1) v‖ ≤ ε * ‖v‖) :
    ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin (invSqrt S - 1) v‖ ≤ (2 * ε) * ‖v‖ := by
  rw [← opn_iff _ (by positivity)]
  have hn : ‖S - 1‖ ≤ ε := (opn_iff _ hε0).2 h
  have hsa : IsSelfAdjoint S := hS
  have hspec : ∀ x ∈ spectrum ℝ S, |x - 1| ≤ ε := by
    intro x hx
    have : x - 1 ∈ spectrum ℝ (S - 1) := by
      have e : S - 1 = S - algebraMap ℝ _ 1 := by simp
      rw [e, ← spectrum.sub_singleton_eq]
      exact ⟨x, hx, 1, rfl, rfl⟩
    have := spectrum.norm_le_norm_of_mem this
    simpa using this.trans hn
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (spectrum ℝ S) := by
    refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
    have := abs_le.1 (hspec x hx)
    show x ≠ 0
    have : (0:ℝ) < x := by linarith
    exact this.ne'
  have : invSqrt S - 1 = cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) - 1) S := by
    unfold invSqrt
    rw [cfc_sub _ _ S hcont continuousOn_const, cfc_const_one ℝ S]
  rw [this]
  exact norm_cfc_le (by positivity) (fun x hx => scalar_bd hε (hspec x hx))


theorem entry_le_of_op {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin A v‖ ≤ c * ‖v‖) (i j : ι) : |A i j| ≤ c := by
  have h1 := h (EuclideanSpace.single j 1)
  have h2 : (Matrix.toEuclideanLin A (EuclideanSpace.single j 1)) i = A i j := by
    simp [Matrix.mulVec, dotProduct]
  have h3 := PiLp.norm_apply_le (Matrix.toEuclideanLin A (EuclideanSpace.single j (1:ℝ))) i
  rw [h2] at h3
  simpa using (h3.trans h1)

theorem ovl_symm (B : SBasis) (ds d : ℝ) (m : ℕ) : (ovl B ds d m).IsHermitian := by
  ext i j
  simp [ovl, mul_comm]

/-- **Löwdin orthogonalization is a Gaussian-small perturbation of the identity.**  For non-degenerate `B`, `ds > 0`
there are `K, κ > 0` such that for every chain length `m` there is `d₁` with, for all `d ≥ d₁`, both the operator norm
(`toEuclideanLin`) and every entry of `invSqrt (ovl) - 1` bounded by `4 m K e^{-κ d²}`. -/
theorem invSqrt_ovl_close {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ m : ℕ, ∃ d₁ : ℝ, ∀ d : ℝ, d₁ ≤ d → 0 ≤ d →
      (∀ v : EuclideanSpace ℝ (SpIdx m),
        ‖Matrix.toEuclideanLin (invSqrt (ovl B ds d m) - 1) v‖ ≤ (4 * m * (K * Real.exp (-κ * d ^ 2))) * ‖v‖) ∧
      (∀ i j : SpIdx m, |(invSqrt (ovl B ds d m) - 1) i j| ≤ 4 * m * (K * Real.exp (-κ * d ^ 2))) := by
  obtain ⟨K, κ, hK, hκ, hc⟩ := ovl_close hB hds
  refine ⟨K, κ, hK, hκ, fun m => ?_⟩
  have ht : Filter.Tendsto (fun d : ℝ => 2 * m * (K * Real.exp (-κ * d ^ 2))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℝ => -κ * d ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) (Filter.tendsto_pow_atTop (by norm_num))
    have := (Real.tendsto_exp_atBot.comp h1).const_mul K |>.const_mul (2 * (m:ℝ))
    simpa [mul_assoc] using this
  obtain ⟨d₁, hd₁⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨d₁, fun d h1 h0 => ?_⟩
  obtain ⟨-, -, hop⟩ := hc d h0 m
  have hε := hd₁ d h1
  have hpos : 0 ≤ 2 * (m:ℝ) * (K * Real.exp (-κ * d ^ 2)) := by positivity
  have hS := invSqrt_close (ovl B ds d m) (ovl_symm B ds d m) hpos hε.le hop
  have e : 2 * (2 * (m:ℝ) * (K * Real.exp (-κ * d ^ 2))) = 4 * m * (K * Real.exp (-κ * d ^ 2)) := by ring
  rw [e] at hS
  exact ⟨hS, entry_le_of_op _ hS⟩

end ASQCI.H2C.Mol
