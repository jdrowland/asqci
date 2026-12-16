import ASQCI.Star.Model
import ASQCI.Star.AdaptTrajectory
import ASQCI.Star.Pooling
import ASQCI.Advantage.Theorem2

open Finset Matrix
open scoped InnerProductSpace

/-! # Proposition 1: assembly (paper App. C.1)

Combines the spectral bounds of `StarModel` (Star/Model.lean), the ADAPT trajectory of `StarAdapt`
(Star/AdaptTrajectory.lean) and the pooling estimates of `StarPooling` (Star/Pooling.lean) into `prop1` (Theorem 2 advantage in expectation for the star family),
`prop1_budget` (explicit shot budget and `N_tot` bound) and `prop1_hyps_satisfiable` (the hypotheses
of `prop1` are jointly satisfiable). -/

namespace ASQCI
namespace StarProp1

lemma sum_Icc_fin (p : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 p, f i = ∑ ℓ : Fin p, f (ℓ.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)) p]
  rw [Finset.range_eq_Ico]
  have := Finset.sum_Ico_add' f 0 p 1
  have e : Icc 1 p = Ico (0+1) (p+1) := by ext; simp
  rw [e, ← this]

lemma prod_Icc_fin (p : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ Icc 1 p, f i = ∏ ℓ : Fin p, f (ℓ.val + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (i+1)) p]
  rw [Finset.range_eq_Ico]
  have := Finset.prod_Ico_add' f 0 p 1
  have e : Icc 1 p = Ico (0+1) (p+1) := by ext; simp
  rw [e, ← this]

lemma t_eq (p i : ℕ) : StarPooling.t p i = StarAdapt.tS p i := by
  simp [StarPooling.t, StarAdapt.tS]
lemma d_eq (p i : ℕ) : StarPooling.d p i = StarAdapt.dS p i := by
  simp [StarPooling.d, StarAdapt.dS, StarPooling.D]

lemma tco_eq (p : ℕ) (ℓ : Fin p) : StarModel.tco p ℓ = StarPooling.t p (ℓ.val + 1) := by
  unfold StarModel.tco StarPooling.t
  by_cases h : ℓ.val = 0
  · simp [h]
  · have : ℓ.val + 1 ≠ 1 := by omega
    simp [h]
lemma dco_eq (p : ℕ) (ℓ : Fin p) : StarModel.dco p ℓ = StarPooling.d p (ℓ.val + 1) := by
  unfold StarModel.dco StarPooling.d StarPooling.D
  by_cases h : ℓ.val = 0
  · simp [h]
  · have : ℓ.val + 1 ≠ 1 := by omega
    simp [h]

lemma xr_pos {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : j ∈ Icc 1 p) : 0 < StarAdapt.xr p j := by
  have hp1 : 1 ≤ p := by omega
  have h := StarAdapt.xr_isRoot hp1 j
  have hj1 := (mem_Icc.1 hj).1
  rcases h.1.lt_or_eq with h0 | h0
  · exact h0
  · exfalso
    have hs := h.2
    have : 0 < StarAdapt.Ssum p j (StarAdapt.xr p j) := by
      unfold StarAdapt.Ssum
      apply Finset.sum_pos
      · intro i hi
        have hi' := mem_Icc.1 hi
        have h1 := StarAdapt.tS_pos hp1 hi'.1 (by have := (mem_Icc.1 hj).2; have := hi'.2; omega)
        have h2 := StarAdapt.dS_ge (p := p) (i := i) hp1
        have h3 := h.1
        have : 0 < StarAdapt.tS p i := by linarith
        positivity
      · exact ⟨1, mem_Icc.2 ⟨le_refl _, hj1⟩⟩
    rw [← hs, ← h0] at this
    exact lt_irrefl _ this

lemma xr_sec {p : ℕ} (hp : 2 ≤ p) : StarPooling.Sec p (StarAdapt.xr p) := by
  intro j hj
  refine ⟨xr_pos hp hj, ?_⟩
  have h := (StarAdapt.xr_isRoot (p := p) (by omega) j).2
  unfold StarAdapt.Ssum at h
  simp_rw [t_eq, d_eq]
  exact h

lemma psi_sq {p : ℕ} (_hp : 2 ≤ p) {j : ℕ} (_hj : j ∈ Icc 1 p) {i : ℕ} (hi : i ∈ Icc 1 p) :
    (StarAdapt.psi p j i) ^ 2 = StarPooling.q p (StarAdapt.xr p) j i := by
  have hi' := mem_Icc.1 hi
  unfold StarPooling.q
  by_cases h : i ∈ Icc 1 j
  · rw [ite_eq_left h]
    have hij := (mem_Icc.1 h).2
    rw [StarAdapt.psi_leaf hi'.1 hij, mul_pow]
    congr 1
    · unfold StarAdapt.alph StarPooling.alphaSq StarPooling.S2
      rw [div_pow, Real.sq_sqrt (by positivity), one_pow]
      simp_rw [div_pow, t_eq, d_eq]
    · rw [t_eq, d_eq, div_pow]
  · rw [ite_eq_right h]
    have : j < i := by simp only [mem_Icc, not_and, not_le] at h; exact h hi'.1
    rw [StarAdapt.psi_big this]; norm_num


section gs
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma gs_parallel (P : Setting Z) (v : EuclideanSpace ℂ Z)
    (hv : Matrix.toEuclideanLin P.H v = (P.E0 : ℂ) • v) :
    v = (inner ℂ P.g v) • P.g := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr P.herm
  have h1 : ∀ i, i ≠ P.i0 → inner ℂ (P.b i) v = 0 := by
    intro i hi
    have h := hsym (P.b i) v
    rw [P.toEuclideanLin_b i, hv, inner_smul_left, inner_smul_right] at h
    have hne : (P.lam i : ℂ) ≠ (P.E0 : ℂ) := by
      have := P.E0_lt_lam hi
      exact_mod_cast (ne_of_gt this)
    have h' : ((P.lam i : ℂ) - P.E0) * inner ℂ (P.b i) v = 0 := by
      simp only [Complex.conj_ofReal] at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h2 | h2
    · exact absurd (sub_eq_zero.mp h2) hne
    · exact h2
  conv_lhs => rw [← (P.b).sum_repr' v]
  rw [Finset.sum_eq_single P.i0]
  · rfl
  · intro i _ hi; rw [h1 i hi, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mu_mul_norm (P : Setting Z) (v : EuclideanSpace ℂ Z)
    (hv : Matrix.toEuclideanLin P.H v = (P.E0 : ℂ) • v) (z : Z) :
    P.mu z * ‖v‖ ^ 2 = ‖v z‖ ^ 2 := by
  have h := gs_parallel P v hv
  set c := inner ℂ P.g v with hc
  have hn : ‖v‖ = ‖c‖ := by
    conv_lhs => rw [h]
    rw [norm_smul, P.norm_g, mul_one]
  have hz : v z = c * P.g z := by
    conv_lhs => rw [h]
    simp
  rw [hn, hz, norm_mul, mul_pow]
  unfold Setting.mu
  ring

end gs


section star
open StarModel
variable {p : ℕ}

lemma gf_normsq (x : ℝ) :
    ∑ z, ‖gf p x z‖ ^ 2 = 1 + ∑ ℓ : Fin p, (cco p x ℓ) ^ 2 := by
  have hsub : ∑ z ∈ insert (e0 : Cfg p) (univ.image eL), ‖gf p x z‖ ^ 2 = ∑ z, ‖gf p x z‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hq : Qn z ≠ 1 := by
      intro h
      rcases Qn_one_cases h with h | ⟨k, h⟩
      · exact hz (Finset.mem_insert.2 (Or.inl h))
      · exact hz (Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)))
    simp [gf_zero_of hq]
  rw [← hsub, Finset.sum_insert, Finset.sum_image]
  · simp [gf_e0, gf_eL]
  · intro a _ b _ h; exact eL_inj h
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
    exact e0_ne_eL k hk.symm

/-- Ground-state probabilities of the star family. -/
theorem mu_star {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (hp : 2 ≤ p) (P : Setting (Cfg p))
    (hP : P.H = starH σ) :
    (∀ z : Cfg p, Qn z ≠ 1 → P.mu z = 0) ∧
    ∀ ℓ : Fin p, P.mu (eL ℓ) = StarPooling.q p (StarAdapt.xr p) p (ℓ.val + 1) := by
  obtain ⟨x, hx0, hxs, hsec, hE0, hHg, -⟩ := (star_spectral_bounds hσ hp).2 P hP
  set v : EuclideanSpace ℂ (Cfg p) := WithLp.toLp 2 (gf p x) with hv
  have hHg' : Matrix.toEuclideanLin P.H v = (P.E0 : ℂ) • v := by rw [hE0]; exact hHg
  have hmu := mu_mul_norm P v hHg'
  have hnorm : ‖v‖ ^ 2 = 1 + ∑ ℓ : Fin p, (cco p x ℓ) ^ 2 := by
    rw [norm_sq_eq_sum]; exact gf_normsq x
  have hpos : 0 < ‖v‖ ^ 2 := by rw [hnorm]; positivity
  constructor
  · intro z hz
    have := hmu z
    have h0 : ‖v z‖ = 0 := by simp [hv, gf_zero_of hz]
    rw [h0] at this
    simpa [hpos.ne'] using this
  · intro ℓ
    -- x = x_p
    have hpm : p ∈ Icc 1 p := mem_Icc.2 ⟨by omega, le_refl _⟩
    have hsecP : x = ∑ i ∈ Icc 1 p, StarPooling.t p i ^ 2 / (StarPooling.d p i + x) := by
      rw [sum_Icc_fin]; simp_rw [← tco_eq, ← dco_eq]; exact hsec
    have hxx : x = StarAdapt.xr p p :=
      StarPooling.secular_root_unique hp hpm hx0 (xr_sec hp p hpm).1 hsecP (xr_sec hp p hpm).2
    have h1 := hmu (eL ℓ)
    have h2 : ‖v (eL ℓ)‖ ^ 2 = (cco p x ℓ) ^ 2 := by
      simp [hv, gf_eL]
    rw [h2] at h1
    have hq : StarPooling.q p (StarAdapt.xr p) p (ℓ.val + 1)
        = (cco p x ℓ) ^ 2 / (1 + ∑ ℓ : Fin p, (cco p x ℓ) ^ 2) := by
      have hmem : ℓ.val + 1 ∈ Icc 1 p := mem_Icc.2 ⟨by omega, by omega⟩
      have hS2 : ∑ i ∈ Icc 1 p, StarPooling.t p i ^ 2 / (StarPooling.d p i + x) ^ 2
          = ∑ ℓ : Fin p, (cco p x ℓ) ^ 2 := by
        rw [sum_Icc_fin]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [cco, div_pow, tco_eq, dco_eq]
      have hnum : StarPooling.t p (ℓ.val + 1) ^ 2 / (StarPooling.d p (ℓ.val + 1) + x) ^ 2
          = (cco p x ℓ) ^ 2 := by
        rw [cco, div_pow, tco_eq, dco_eq]
      unfold StarPooling.q StarPooling.alphaSq StarPooling.S2
      rw [ite_eq_left hmem, ← hxx, hS2, hnum, one_div, inv_mul_eq_div]
    rw [hq, ← hnorm, eq_div_iff hpos.ne']
    exact h1

end star


section assembly
open StarModel
variable {p : ℕ}

/-- sum over `S0ᶜ = {e0}ᶜ` of something supported on the one-excitation leaves -/
lemma sum_compl_e0 (F : Cfg p → ℝ) (hF : ∀ z, Qn z ≠ 1 → F z = 0) :
    ∑ z ∈ ({(e0 : Cfg p)} : Finset (Cfg p))ᶜ, F z = ∑ ℓ : Fin p, F (eL ℓ) := by
  rw [← Finset.sum_image (f := F) (s := (univ : Finset (Fin p))) (g := eL)
    (fun a _ b _ h => eL_inj h)]
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
    simpa using (e0_ne_eL k).symm
  · intro z hz hz'
    apply hF
    intro h
    rcases Qn_one_cases h with h | ⟨k, h⟩
    · simp [h] at hz
    · exact hz' (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)

/-- **Proposition 1 (assembled).** Star family, `p = n - 1 ≥ 2` leaves, any sign convention `σ`
(`SignOK`), `P` a `Setting` with `P.H = starH σ` (exists: `star_spectral_bounds`). `s`, `sel` is an
ADAPT run (Algorithm 2) over the pool `{A_ik}` with exact global reoptimization; circuit `j`
(depth `j+1`) of the shot model `M` outputs configurations with probabilities `|⟨z|s_{j+1}⟩|²`
on the one-excitation configurations and none elsewhere; `S0 = {z_0}`; every circuit gets
`N ≥ 2560 p² log(8192 p⁵)` shots. Then `W ≤ 8p³`, `Δ ≥ 1`, and for every depth `j`:
`W M_pool ≤ (1/2) Δ M_j^single` (so strict ASQCI advantage in expectation), and
`N_tot ≤ 46081 n³ log n` for the paper's `N`. -/
theorem prop1 {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (hp : 2 ≤ p) (P : Setting (Cfg p))
    (hP : P.H = starH σ)
    (M : Shots.ShotModel (Cfg p) (Fin p))
    (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ)
    (h0 : s 0 = StarAdapt.e0)
    (hsel : ∀ j < p, (sel j).1 < (sel j).2 ∧ (sel j).2 ≤ p ∧
      ∀ i k, i < k → k ≤ p → |StarAdapt.grad p i k (s j)| ≤ |StarAdapt.grad p (sel j).1 (sel j).2 (s j)|)
    (hopt : ∀ j < p, StarAdapt.IsGlobalOpt p sel (j+1) (s (j+1)))
    (hq_leaf : ∀ (j ℓ : Fin p), Shots.q M j (eL ℓ) = (s (j.val+1) (ℓ.val+1)) ^ 2)
    (hq_out : ∀ (j : Fin p) (z : Cfg p), Qn z ≠ 1 → Shots.q M j z = 0)
    (N : ℕ) (hN : 2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) ≤ N) :
    (P.width ≤ 8 * (p:ℝ) ^ 3 ∧ 1 ≤ P.gap) ∧
    (∀ j : Fin p,
      0 < ∑ z ∈ ({(e0 : Cfg p)} : Finset (Cfg p))ᶜ, P.mu z * (1 - Shots.q M j z) ^ (p * N) ∧
      P.width * Shots.Mpool M (fun _ => N) {(e0 : Cfg p)} P.mu ≤
        1 / 2 * (P.gap * ∑ z ∈ ({(e0 : Cfg p)} : Finset (Cfg p))ᶜ,
          P.mu z * (1 - Shots.q M j z) ^ (p * N))) ∧
    (∀ j : Fin p,
      Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained {(e0 : Cfg p)} ω))
        < Shots.expect (M.single j) (fun _ : Unit => p * N)
            (fun ω => ES P.H (Shots.retained {(e0 : Cfg p)} ω))) := by
  have hp1 : 1 ≤ p := by omega
  have : Nontrivial (Cfg p) := inferInstance
  obtain ⟨hmu_out, hmu_leaf⟩ := mu_star hσ hp P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, hgap, -, hW2⟩ := (star_spectral_bounds hσ hp).2 P hP
  have hsec := xr_sec hp
  have htraj := StarAdapt.trajectory hp1 s sel h0 hsel hopt
  -- probabilities of the circuits
  have hqj : ∀ j ℓ : Fin p, Shots.q M j (eL ℓ) = StarPooling.q p (StarAdapt.xr p) (j.val+1) (ℓ.val+1) := by
    intro j ℓ
    rw [hq_leaf]
    have hj : j.val + 1 ∈ Icc 1 p := mem_Icc.2 ⟨by omega, by omega⟩
    have hl : ℓ.val + 1 ∈ Icc 1 p := mem_Icc.2 ⟨by omega, by omega⟩
    rw [← psi_sq hp hj hl]
    rcases (htraj (j.val+1) (by omega)).1 with h | h
    · rw [h]
    · rw [h]; simp
  have hMpool : Shots.Mpool M (fun _ => N) {(e0 : Cfg p)} P.mu
      = StarPooling.Mpool p (StarAdapt.xr p) N := by
    unfold Shots.Mpool StarPooling.Mpool
    rw [sum_compl_e0 _ (fun z hz => by rw [hmu_out z hz, zero_mul]), sum_Icc_fin]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [hmu_leaf, prod_Icc_fin]
    simp_rw [hqj]
  have hMs : ∀ j : Fin p, ∑ z ∈ ({(e0 : Cfg p)} : Finset (Cfg p))ᶜ, P.mu z * (1 - Shots.q M j z) ^ (p * N)
      = StarPooling.Msingle p (StarAdapt.xr p) (p * N) (j.val + 1) := by
    intro j
    unfold StarPooling.Msingle
    rw [sum_compl_e0 _ (fun z hz => by rw [hmu_out z hz, zero_mul]), sum_Icc_fin]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [hmu_leaf, hqj]
  have hW0 : 0 ≤ P.width := P.width_pos.le
  have key : ∀ j : Fin p, 0 < StarPooling.Msingle p (StarAdapt.xr p) (p * N) (j.val + 1) ∧
      P.width * StarPooling.Mpool p (StarAdapt.xr p) N ≤
        1 / 2 * (P.gap * StarPooling.Msingle p (StarAdapt.xr p) (p * N) (j.val + 1)) := by
    intro j
    have hj : j.val + 1 ∈ Icc 1 p := mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨hpos, hratio⟩ := StarPooling.star_pooling_advantage hp hsec N hN P.width P.gap hW0 hW2 hgap hj
    refine ⟨hpos, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hratio
    exact hratio
  refine ⟨⟨hW2, hgap⟩, fun j => ?_, fun j => ?_⟩
  · rw [hMs j, hMpool]
    exact key j
  · have hsum : ∑ _i : Fin p, N = p * N := by simp
    have h2 := Advantage.theorem2 P M (fun _ => N) (S0 := {(e0 : Cfg p)}) (Finset.singleton_nonempty _)
      (fun j => ?_) j
    · rw [hsum] at h2; exact h2
    have := key j
    rw [hMpool]
    have hs := hMs j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hs]
    have hΔ : 0 < P.gap := P.gap_pos
    nlinarith [this.1, this.2]



/-- Proposition 1 with the paper's shot budget `N = ⌈2560 p² log(8192 p⁵)⌉`: strict advantage at
every depth and `N_tot = p N ≤ 46081 n³ log n` (`n = p+1`; upper bound, `O` convention). -/
theorem prop1_budget {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (hp : 2 ≤ p) (P : Setting (Cfg p))
    (hP : P.H = starH σ)
    (M : Shots.ShotModel (Cfg p) (Fin p))
    (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ)
    (h0 : s 0 = StarAdapt.e0)
    (hsel : ∀ j < p, (sel j).1 < (sel j).2 ∧ (sel j).2 ≤ p ∧
      ∀ i k, i < k → k ≤ p → |StarAdapt.grad p i k (s j)| ≤ |StarAdapt.grad p (sel j).1 (sel j).2 (s j)|)
    (hopt : ∀ j < p, StarAdapt.IsGlobalOpt p sel (j+1) (s (j+1)))
    (hq_leaf : ∀ (j ℓ : Fin p), Shots.q M j (eL ℓ) = (s (j.val+1) (ℓ.val+1)) ^ 2)
    (hq_out : ∀ (j : Fin p) (z : Cfg p), Qn z ≠ 1 → Shots.q M j z = 0) :
    (∀ j : Fin p,
      Shots.expect M (fun _ => ⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊)
          (fun ω => ES P.H (Shots.retained {(e0 : Cfg p)} ω))
        < Shots.expect (M.single j)
            (fun _ : Unit => p * ⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊)
            (fun ω => ES P.H (Shots.retained {(e0 : Cfg p)} ω))) ∧
    ((p * ⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊ : ℕ) : ℝ) ≤
      46081 * ((p:ℝ) + 1) ^ 3 * Real.log ((p:ℝ) + 1) :=
  ⟨(prop1 hσ hp P hP M s sel h0 hsel hopt hq_leaf hq_out _ (Nat.le_ceil _)).2.2,
    StarPooling.star_shot_budget_bigO hp⟩

/-- Non-vacuity: the hypotheses of `prop1` are jointly satisfiable (`s = ψ`, `sel = A_{0,j+1}`,
and a shot model realising `|⟨z|ψ_{j+1}⟩|²`), and a `Setting` with `H = starH σ` exists. -/
theorem prop1_hyps_satisfiable {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (hp : 2 ≤ p) :
    (∃ P : Setting (Cfg p), P.H = starH σ) ∧
    ∃ M : Shots.ShotModel (Cfg p) (Fin p),
      (∀ (j ℓ : Fin p), Shots.q M j (eL ℓ) = (StarAdapt.psi p (j.val+1) (ℓ.val+1)) ^ 2) ∧
      (∀ (j : Fin p) (z : Cfg p), Qn z ≠ 1 → Shots.q M j z = 0) := by
  refine ⟨(star_spectral_bounds hσ hp).1, ?_⟩
  have hp1 : 1 ≤ p := by omega
  let w : Fin p → Option (Cfg p) → ℝ := fun j o =>
    match o with
    | none => 0
    | some z => (if z = e0 then (StarAdapt.psi p (j.val+1) 0) ^ 2 else 0)
        + ∑ ℓ : Fin p, if z = eL ℓ then (StarAdapt.psi p (j.val+1) (ℓ.val+1)) ^ 2 else 0
  have hnn : ∀ j o, 0 ≤ w j o := by
    intro j o
    cases o with
    | none => exact le_refl _
    | some z =>
      show 0 ≤ (if z = e0 then _ else 0) + ∑ ℓ : Fin p, _
      positivity
  have hsum : ∀ j : Fin p, ∑ o, w j o = 1 := by
    intro j
    rw [Fintype.sum_option]
    show 0 + ∑ z : Cfg p, ((if z = e0 then (StarAdapt.psi p (j.val+1) 0) ^ 2 else 0)
        + ∑ ℓ : Fin p, if z = eL ℓ then (StarAdapt.psi p (j.val+1) (ℓ.val+1)) ^ 2 else 0) = 1
    rw [zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq' univ e0, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 := StarAdapt.ip_psi_self (p := p) (j := j.val+1) hp1 (by omega)
    unfold StarAdapt.ip at h1
    rw [StarAdapt.sum_range_split, sum_Icc_fin] at h1
    simp only [sq]
    linarith
  refine ⟨⟨w, hnn, fun j => by convert hsum j⟩, fun j ℓ => ?_, fun j z hz => ?_⟩
  · show w j (some (eL ℓ)) = _
    simp only [w]
    have hne : (eL ℓ : Cfg p) ≠ e0 := (e0_ne_eL ℓ).symm
    simp only [hne, ite_false, zero_add]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro k _ hk
      have : (eL ℓ : Cfg p) ≠ eL k := fun h => hk (eL_inj h).symm
      simp [this]
    · simp
  · show w j (some z) = 0
    simp only [w]
    have h1 : z ≠ e0 := fun h => hz (h ▸ Qn_e0)
    have h2 : ∀ ℓ : Fin p, z ≠ eL ℓ := fun ℓ h => hz (h ▸ Qn_eL ℓ)
    simp [h1, h2]

end assembly

end StarProp1
end ASQCI
