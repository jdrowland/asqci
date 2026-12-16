import ASQCI.H2C.Model
import ASQCI.H2.Proposition2
import ASQCI.H2C.TrajDerive
import ASQCI.H2C.SamplingBridge
import ASQCI.H2C.ReferenceSpectrum
import ASQCI.H2.SiteWire
import ASQCI.H2.Optimality
import ASQCI.H2.Selection
import ASQCI.H2.GroupBounds
import ASQCI.H2.PoolingThreshold
import ASQCI.Advantage.Theorem2

/-!
# Proposition 2 for an abstract H₂ chain: `prop2_closed`

The statement of Proposition 2 for a chain of `m` H₂ molecules given by abstract one-molecule inputs
(`H2Chem`), with the ADAPT trajectory derived rather than assumed; the STO-3G specialization
(`prop2_sto3g`) is in `H2C/Mol/Proposition2.lean`.  Proof assembly:
* `AllocLe`, `PoolLe`: the finite-coupling threshold chain with `s ≤ 1` in place of `s < 1` (the seed
  `s = sin² θ_s` equals `1` iff `θ_g = π/8 + 1/200`, which `H2Chem` does not exclude).  The `_s1` theorems
  `pooling_threshold_s1`, `pooling_threshold_model_s1`, `pooling_threshold_angles_s1`,
  `pooling_threshold_optimal_s1` are the versions of `H2Adv.pooling_threshold`, `H2Group.pooling_threshold_model`,
  `H2Sel.pooling_threshold_angles`, `H2Opt.pooling_threshold_optimal` with the hypothesis `s < 1` weakened to
  `s ≤ 1`; their conclusions additionally export `0 < min_j omitW (fs j) P.g` alongside the ratio bound
  `< 1`.  Everything else in the statements is unchanged;
* `Prop2.site_opt`: `H2Site.site_wire` applied to the pair generator of a corrected molecule;
* the trajectory (`TrajDerive.trajectory_derived`), sampling forms (`SamplingBridge.sampling_bridge`),
  reference spectrum (`exists_setting_H0`) and Theorem 2 (`Advantage.theorem2_min`) are wired in `prop2_closed`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Filter ASQCI.Adapt

namespace ASQCI
namespace H2C

section Aux
open Real Filter Topology ASQCI.H2Pair ASQCI.H2Alloc ASQCI.H2Pert ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel
  ASQCI.H2Opt

namespace AllocLe

/-- Basic facts on the allocation fraction. -/
theorem alloc_basic_s1 {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s ≤ 1)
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
theorem round_exponent_s1 {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s ≤ 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (N : ℕ) :
    ⌊lam q s u * N + 1/2⌋₊ ≤ N ∧
    (N : ℝ) * gam q s u - amax u ≤
      (⌊lam q s u * N + 1/2⌋₊ : ℝ) * a1 s u + ((N : ℝ) - ⌊lam q s u * N + 1/2⌋₊) * b1 q u ∧
    (N : ℝ) * gam q s u - amax u ≤
      (⌊lam q s u * N + 1/2⌋₊ : ℝ) * a0 s u + ((N : ℝ) - ⌊lam q s u * N + 1/2⌋₊) * b0 q u := by
  obtain ⟨hl0, hl1, hb, ha, hg, hbg⟩ := alloc_basic_s1 hq0 hq hs hs1 hu hu2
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
    have hamax : a1 s u ≤ amax u := by rw [amax_eq]; exact aa_le hu hs1 (by nlinarith)
    have hb1 : 0 < b1 q u := aa_pos hq0 hu (by nlinarith)
    have hd : 0 < a1 s u - b1 q u := by linarith
    have e : (N0 : ℝ) * a1 s u + ((N : ℝ) - N0) * b1 q u
        = N * gam q s u + (N0 - l * N) * (a1 s u - b1 q u) := by
      unfold gam; rw [← hl]; ring
    rw [e]
    have : -(1/2 : ℝ) ≤ N0 - l * N := by linarith
    nlinarith
  · have hamax : b0 q u ≤ amax u := by rw [amax_eq]; exact aa_le hu (by linarith) (by nlinarith)
    have ha0 : 0 ≤ a0 s u := by
      unfold a0 aa
      have h1 : 0 < 1 - (1 - s) * u := by nlinarith
      have h2 : 1 - (1 - s) * u ≤ 1 := by nlinarith
      linarith [Real.log_nonpos h1.le h2]
    have hd : 0 < b0 q u - a0 s u := by linarith
    have e : (N0 : ℝ) * a0 s u + ((N : ℝ) - N0) * b0 q u
        = N * gam q s u - (N0 - l * N) * (b0 q u - a0 s u) := by
      rw [hg]; ring
    rw [e]
    have : (N0 : ℝ) - l * N ≤ 1/2 := by linarith
    nlinarith


/-- Pooled no-hit probabilities of the paired configurations (`x₁ = 1`, `x₁ = 0`)
are at most `exp(-Nγ + a_max)`. -/
theorem pooled_bound_s1 {q s u : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (hs1 : s ≤ 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (N : ℕ) :
    (1 - s * u) ^ ⌊lam q s u * N + 1/2⌋₊ * (1 - q * u) ^ (N - ⌊lam q s u * N + 1/2⌋₊)
        ≤ Real.exp (-(N * gam q s u) + amax u) ∧
    (1 - (1 - s) * u) ^ ⌊lam q s u * N + 1/2⌋₊ * (1 - (1 - q) * u) ^ (N - ⌊lam q s u * N + 1/2⌋₊)
        ≤ Real.exp (-(N * gam q s u) + amax u) := by
  obtain ⟨hNN, h1, h2⟩ := round_exponent_s1 hq0 hq hs hs1 hu hu2 N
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
theorem single_bound_s1 {q s : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s) (_hs1 : s ≤ 1)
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


/-- Capstone: with `N_tot = Ntot`, the pooled/single bounds and the spectral bounds
`W ≤ m w_loc`, `Δ ≥ Δ_loc` give ratio `≤ 1/2`. The missing-mass quantities `Mp`, `Mmin` are
abstract; their hypotheses are exactly the bounds proved in `pooled_bound_s1`/`single_bound_s1`. -/
theorem ratio_le_half_s1 {q s Δl w W Δ Mp Mmin : ℝ} (hq0 : 0 < q) (hq : q < 1/2) (hs : 1/2 < s)
    (hs1 : s ≤ 1) (hΔl : 0 < Δl) (hw : 0 < w) (m : ℕ) (hm : 2 ≤ m)
    (hΔ : Δl ≤ Δ) (hW0 : 0 ≤ W) (hW : W ≤ m * w) (hMp0 : 0 ≤ Mp)
    (hMp : Mp ≤ Real.exp (-((Ntot q s Δl w m : ℕ) * gam q s (um m)) + amax (um m)))
    (hMmin : q ^ m * Real.exp (-((Ntot q s Δl w m : ℕ) * bet q s (um m))) ≤ Mmin) :
    W * Mp / (Δ * Mmin) ≤ 1 / 2 := by
  obtain ⟨_, _, _, _, _, hbg⟩ := alloc_basic_s1 hq0 hq hs hs1 (um_pos m) (um_le_half hm)
  have hgb : 0 < gam q s (um m) - bet q s (um m) := by linarith
  have h1 := ratio_bound m (Ntot q s Δl w m) hq0 hw hΔl hΔ hW0 hW hMp0 hMp hMmin
  refine h1.trans (budget_half m _ (by omega) hq0 hw hΔl hgb ?_)
  unfold Ntot
  exact Nat.le_ceil _
end AllocLe

open ASQCI.H2C.AllocLe

namespace PoolLe

section zero
variable {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA)
include hJ hd

theorem Uf_zero_le_s1 {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s ≤ 1) (N : ℕ) :
    Uf EB EA J m ⌊lam (qq EB EA J) s (um m) * N + 1/2⌋₊ (N - ⌊lam (qq EB EA J) s (um m) * N + 1/2⌋₊)
        s (um m) 0 ≤ Real.exp (-(N * gam (qq EB EA J) s (um m)) + amax (um m)) := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  obtain ⟨h1, h2⟩ := pooled_bound_s1 hq'.1 hq'.2 hs hs1 (um_pos m) (um_le_half hm) N
  unfold Uf
  rw [qm_zero, qp_zero]
  set q := qq EB EA J
  set E := Real.exp (-(N * gam q s (um m)) + amax (um m))
  have hu := um_pos m
  have hu2 := um_le_half hm
  have hb0 := bm_nonneg (q := q) hq'.1.le (by linarith) (by omega : 1 ≤ m)
  have hb1 : q + bmf q m ≤ 1 := by unfold bmf; have : 0 ≤ (1 - q) ^ m := pow_nonneg (by linarith) m; linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have e1 : q * (1 - s * um m) ^ ⌊lam q s (um m) * N + 1/2⌋₊ *
      (1 - q * um m) ^ (N - ⌊lam q s (um m) * N + 1/2⌋₊) = q * ((1 - s * um m) ^ ⌊lam q s (um m) * N + 1/2⌋₊ *
      (1 - q * um m) ^ (N - ⌊lam q s (um m) * N + 1/2⌋₊)) := by ring
  have e2 : bmf q m * (1 - (1 - s) * um m) ^ ⌊lam q s (um m) * N + 1/2⌋₊ *
      (1 - (1 - q) * um m) ^ (N - ⌊lam q s (um m) * N + 1/2⌋₊) = bmf q m * ((1 - (1 - s) * um m) ^ ⌊lam q s (um m) * N + 1/2⌋₊ *
      (1 - (1 - q) * um m) ^ (N - ⌊lam q s (um m) * N + 1/2⌋₊)) := by ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hq'.1.le, mul_le_mul_of_nonneg_left h2 hb0]


theorem Lmin_zero_ge_s1 {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s ≤ 1) (N : ℕ) :
    (qq EB EA J) ^ m * Real.exp (-(N * bet (qq EB EA J) s (um m))) ≤
      Lmin EB EA J m N s (um m) 0 := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  obtain ⟨hs1', hs2'⟩ := single_bound_s1 hq'.1 hq'.2 hs hs1 m hm N
  have hu := um_pos m
  have hu2 := um_le_half hm
  have hum : um m = 1 / 2 ^ (m - 1) := rfl
  unfold Lmin
  apply Finset.le_inf'
  intro j hj
  have hjm : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  unfold Lj
  set q := qq EB EA J with hqdef
  by_cases hj0 : j = 0
  · simp only [hj0, ite_true]
    have h1 := hs2'
    rw [← hum] at h1
    have hb := bm_ge (q := q) hq'.1.le (by linarith) hm
    have p3 : 0 < 1 - (1 - s) * um m := by nlinarith
    have hp : 0 ≤ (1 - (1 - s) * um m) ^ N := pow_nonneg p3.le N
    have hq1 : 0 ≤ q * (1 - s * um m) ^ N := by
      have : 0 < 1 - s * um m := by nlinarith
      exact mul_nonneg hq'.1.le (pow_nonneg this.le N)
    have := mul_le_mul_of_nonneg_right hb hp
    rw [hqdef] at *
    nlinarith
  · simp only [hj0, ite_false]
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have h1 := hs1' j hj1 hjm
    rw [← hum] at h1
    rw [qm_zero, qp_zero]
    have hqj : q ^ m ≤ q ^ j := pow_le_pow_of_le_one hq'.1.le (by linarith) hjm
    have hP : ∀ r, r ≤ j → Pjr m j r q q ≤ 1 := by
      intro r hr
      unfold Pjr
      have a1 : (2:ℝ) ^ j / 2 ^ m ≤ 1 := by
        rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hjm
      have a2 : q ^ r ≤ 1 := pow_le_one₀ hq'.1.le (by linarith)
      have a3 : (1 - q) ^ (j - r) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have a4 : 0 ≤ (2:ℝ) ^ j / 2 ^ m := by positivity
      have a5 : 0 ≤ q ^ r := pow_nonneg hq'.1.le r
      have a6 : 0 ≤ (1 - q) ^ (j - r) := pow_nonneg (by linarith) _
      exact (mul_le_mul ((mul_le_mul a1 a2 a5 zero_le_one).trans_eq (one_mul 1)) a3 a6 zero_le_one).trans_eq (one_mul 1)
    have hw : ∀ r ∈ Finset.range (j + 1), 0 ≤ wjr q m j r * (1 - Pjr m j r q q) ^ N := by
      intro r hr
      have hrj : r ≤ j := by simpa [Nat.lt_succ_iff] using hr
      apply mul_nonneg _ (pow_nonneg (by linarith [hP r hrj]) N)
      unfold wjr
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, ite_true]
        have : (1 - q) ^ m ≤ (1 - q) ^ j := pow_le_pow_of_le_one (by linarith) (by linarith) hjm
        linarith
      · simp only [hr0, ite_false, sub_zero]
        have : 0 ≤ (1 - q) ^ (j - r) := pow_nonneg (by linarith) _
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq'.1.le r)) this
    have hsingle := Finset.single_le_sum hw (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hwj : wjr q m j j = q ^ j := by
      unfold wjr; simp [hj0]
    have hPj : Pjr m j j q q = 2 ^ j / 2 ^ m * q ^ j := by
      unfold Pjr; simp
    rw [hwj, hPj] at hsingle
    have hpow : 0 ≤ (1 - 2 ^ j / 2 ^ m * q ^ j) ^ N := by
      have := hP j le_rfl; rw [hPj] at this
      exact pow_nonneg (by linarith) N
    calc q ^ m * Real.exp (-(N * bet q s (um m))) ≤ q ^ m * (1 - 2 ^ j / 2 ^ m * q ^ j) ^ N := h1
      _ ≤ q ^ j * (1 - 2 ^ j / 2 ^ m * q ^ j) ^ N := mul_le_mul_of_nonneg_right hqj hpow
      _ ≤ _ := hsingle


theorem Ffun_zero_s1 {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s ≤ 1) {w Dl : ℝ}
    (hDl : 0 < Dl) (hw : 0 < w) :
    Ffun EB EA J m (N0f (qq EB EA J) s Dl w m)
      (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m) s (um m) w Dl 0 ≤ 1 / 2 ∧
    0 < Lmin EB EA J m (Ntot (qq EB EA J) s Dl w m) s (um m) 0 := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  set N := Ntot (qq EB EA J) s Dl w m with hN
  have hNN : N0f (qq EB EA J) s Dl w m ≤ N := (round_exponent_s1 hq'.1 hq'.2 hs hs1 (um_pos m) (um_le_half hm) N).1
  have hsum : N0f (qq EB EA J) s Dl w m + (N - N0f (qq EB EA J) s Dl w m) = N := by omega
  have hU := Uf_zero_le_s1 hJ hd hm hs hs1 N
  have hL := Lmin_zero_ge_s1 hJ hd hm hs hs1 N
  have hLpos : 0 < Lmin EB EA J m N s (um m) 0 :=
    lt_of_lt_of_le (by have := hq'.1; positivity) hL
  refine ⟨?_, hLpos⟩
  have hU0 : 0 ≤ Uf EB EA J m (N0f (qq EB EA J) s Dl w m) (N - N0f (qq EB EA J) s Dl w m) s (um m) 0 :=
    by
      unfold Uf
      rw [qm_zero, qp_zero]
      have hu := um_pos m
      have hu2 := um_le_half hm
      have hb0 := bm_nonneg (q := qq EB EA J) hq'.1.le (by linarith) (by omega : 1 ≤ m)
      have p1 : 0 ≤ 1 - s * um m := by nlinarith
      have p2 : 0 ≤ 1 - qq EB EA J * um m := by nlinarith
      have p3 : 0 ≤ 1 - (1 - s) * um m := by nlinarith
      have p4 : 0 ≤ 1 - (1 - qq EB EA J) * um m := by nlinarith
      have := hq'.1.le
      positivity
  unfold Ffun
  rw [hsum]
  simp only [tf, zero_div, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Real.sqrt_one, one_mul]
  rw [Real.sq_sqrt hU0, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hLpos.le]
  have := ratio_le_half_s1 hq'.1 hq'.2 hs hs1 hDl hw m hm le_rfl (by positivity) le_rfl hU0
    hU hL
  simpa using this


end zero

section chain
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]

theorem ratio_le_F_s1 (EB EA J : ℝ) (m N0 N1 : ℕ) (s u w Dl ε : ℝ) {P P0 : Setting Z}
    (hc : Close P P0 ε) (hε0 : 0 ≤ ε) (hεD : 2 * ε < Dl) (hDl : Dl ≤ P0.gap)
    (hW0 : P0.width ≤ m * w)
    (hG : 0 < Gf EB EA J m N0 N1 s u Dl ε)
    (fp : Z → ℝ) (fs : ℕ → Z → ℝ)
    (hfp0 : ∀ z, 0 ≤ fp z) (hfp1 : ∀ z, fp z ≤ 1)
    (hfs0 : ∀ j z, 0 ≤ fs j z) (hfs1 : ∀ j z, fs j z ≤ 1)
    (hU : omitW fp P0.g ≤ Uf EB EA J m N0 N1 s u ε)
    (hL : ∀ j ∈ Finset.range (m + 1), Lmin EB EA J m (N0 + N1) s u ε ≤ omitW (fs j) P0.g) :
    0 < (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) ∧ P.width * omitW fp P.g /
      (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) ≤
      Ffun EB EA J m N0 N1 s u w Dl ε := by
  have hDl0 : 0 < Dl - 2 * ε := by linarith
  have hεD1 : ε < Dl := by linarith
  have ht0 : 0 ≤ tf Dl ε := div_nonneg hε0 (by linarith)
  have hsin := sin_alpha_le hc hε0 hDl hεD1
  have hg : ‖P.g‖ = 1 := P.norm_g
  have hg0 : ‖P0.g‖ = 1 := P0.norm_g
  -- positivity of the lower bound
  have hMl : 0 < (max (Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2 := by
    by_contra hneg
    have : Gf EB EA J m N0 N1 s u Dl ε ≤ 0 := by
      unfold Gf
      have : (max (Real.sqrt (1 - tf Dl ε ^ 2) *
        Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2 ≤ 0 := not_lt.mp hneg
      nlinarith
    linarith
  have hLmin0 : 0 ≤ Lmin EB EA J m (N0 + N1) s u ε := by
    by_contra hneg
    have hL' : Lmin EB EA J m (N0 + N1) s u ε < 0 := not_le.mp hneg
    rw [Real.sqrt_eq_zero_of_nonpos hL'.le, mul_zero, zero_sub,
      max_eq_right (by linarith)] at hMl
    simp at hMl
  have hWu : P.width ≤ m * w + 2 * ε := by
    have := width_le hc; linarith
  have hΔl : Dl - 2 * ε ≤ P.gap := by
    have := gap_ge hc; linarith
  have hMp := omitW_upper fp hfp0 hfp1 hg hg0 (t := tf Dl ε) hsin hU
  have hMs : (max (Real.sqrt (1 - tf Dl ε ^ 2) * Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2 ≤
      (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) := by
    apply Finset.le_inf'
    intro j hj
    exact omitW_lower (fs j) (hfs0 j) (hfs1 j) hg hg0 (t := tf Dl ε) hsin hLmin0 (hL j hj)
  have hMp0 : 0 ≤ omitW fp P.g := Finset.sum_nonneg fun z _ => mul_nonneg (hfp0 z) (sq_nonneg _)
  refine ⟨lt_of_lt_of_le hMl hMs, ?_⟩
  rw [Ffun_eq]
  unfold Gf at hG ⊢
  exact ratio_le hWu hΔl hDl0 hMp0 hMp hMs hMl P.width_pos.le


/-- **Finite-coupling threshold** (Prop. h2-pooling-advantage, finite-coupling step).
Given the pair-block data (`J>0`, `δ>0`), `q = sin²θ_g`, seed `s ∈ (1/2,1)`, the shot budget `N_tot`
and rounded split `N0 + N1 = N_tot`, there is `ε* ∈ (0,ρ)` such that for every perturbation
`‖H - H⁰‖ ≤ ε ≤ ε*` and every pair of no-hit functions whose reference omitted weights obey the
group bounds `U(ε)`, `L(ε)`, the ratio `W M_pool/(Δ min_j M_j^single) < 1`; and `‖V(d)‖ ≤ ε*`
for all large `d`. -/
theorem pooling_threshold_s1 {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s ≤ 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ Dl / 2) {Vn : ℝ → ℝ}
    (hV : Tendsto Vn atTop (𝓝 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        omitW fp P0.g ≤ Uf EB EA J m (N0f (qq EB EA J) s Dl w m)
          (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m) s (um m) ε →
        (∀ j ∈ Finset.range (m + 1), Lmin EB EA J m (Ntot (qq EB EA J) s Dl w m) s (um m) ε ≤
          omitW (fs j) P0.g) →
        0 < (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) ∧
          P.width * omitW fp P.g / (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  set q := qq EB EA J
  set N := Ntot q s Dl w m
  set N0 := N0f q s Dl w m
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hNN : N0 ≤ N := (round_exponent_s1 hq0 hq hs hs1 (um_pos m) (um_le_half hm) N).1
  have hsum : N0 + (N - N0) = N := by omega
  obtain ⟨hF0, hL0⟩ := Ffun_zero_s1 hJ hd hm hs hs1 hDl hw
  have hL0' : 0 < Lmin EB EA J m (N0 + (N - N0)) s (um m) 0 := by rw [hsum]; exact hL0
  obtain ⟨hGc, hG0⟩ := Gf_contAt EB EA J m N0 (N - N0) s (um m) Dl hDl hL0'
  have hFc := Ffun_contAt EB EA J m N0 (N - N0) s (um m) w Dl hDl hL0'
  obtain ⟨εs, h1, h2, h3, D, hD⟩ := exists_thr (F := Ffun EB EA J m N0 (N - N0) s (um m) w Dl)
    (G := Gf EB EA J m N0 (N - N0) s (um m) Dl) hFc.continuousWithinAt (by linarith)
    hGc.continuousWithinAt hG0 hρ hV hVn
  refine ⟨εs, h1, h2, fun ε he0 he1 Z _ _ _ P P0 hc hgap hW fp fs a b c d hU hL => ?_, D, hD⟩
  obtain ⟨hFlt, hGpos⟩ := h3 ε he0 he1
  have := ratio_le_F_s1 EB EA J m N0 (N - N0) s (um m) w Dl ε hc he0 (by linarith) hgap hW hGpos fp fs
    a b c d hU (by rw [hsum]; exact hL)
  exact ⟨this.1, lt_of_le_of_lt this.2 hFlt⟩

end chain

/-- **Finite-coupling pooling threshold with the sampling model discharged.**
Version of `pooling_threshold_s1` in which the group bounds `U(ε)`, `L_j(ε)` are no longer hypotheses but are
derived from the product sampling model of Appendix C.2.  Remaining hypotheses (labelled):
* (config model) `zc` embeds the paired configurations `x ∈ {0,1}^m` into `Z`; `P0.g` is supported on them with
  `|g⁰(z(x))|² = q^{|x|}(1-q)^{m-|x|}`; the all-bonding `x = 0` is the initial set `S_0` (no-hit function 0 there);
* (ADAPT trajectory, assumed at this stage; derived in `TrajDerive.trajectory_derived`) circuit `j ≥ 1` has the first `j` molecules (after relabeling) corrected with
  antibonding probabilities `p j r ∈ [q_-(ε), q_+(ε)]` and the rest at `η(π/4)`; circuit 0 is the seed state;
  only `C_0, C_1` are sampled (`N_0 + N_1 = N_tot`), every single circuit gets `N_tot` shots;
* radius: `ε*` additionally `< J`, `< δ/2` (selection radius) so that `0 < q_- ≤ q_+ < 1/2`. -/
theorem pooling_threshold_model_s1 {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s ≤ 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ Dl / 2) {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (p : ℕ → Fin m → ℝ), (∀ j r, qm EB EA J ε ≤ p j r ∧ p j r ≤ qp EB EA J ε) →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        (∀ x, fp (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (N0f (qq EB EA J) s Dl w m) *
          (1 - circProb m 1 (p 1) x) ^ (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (p j) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        0 < (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) ∧
          P.width * omitW fp P.g / (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs0, h1, h2, h3, D, hD⟩ := pooling_threshold_s1 hJ hd hm hs hs1 hDl hw hρ hρD hV hVn
  have hJ2 : 0 < J / 2 := by positivity
  have hd4 : 0 < dl EB EA / 4 := by positivity
  refine ⟨min εs0 (min (J / 2) (dl EB EA / 4)), lt_min h1 (lt_min hJ2 hd4), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) h2
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  · intro ε he0 he1 Z _ _ _ P P0 hc hgap hW zc hinj hsupp hmu p hp fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
    have he1' : ε ≤ εs0 := he1.trans (min_le_left _ _)
    have hεJ : ε < J := lt_of_le_of_lt (he1.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    have hεd : ε < dl EB EA / 2 :=
      lt_of_le_of_lt (he1.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
    obtain ⟨hq0, hq⟩ := q_mem hJ hd
    obtain ⟨hqm0, hqmp, hqp⟩ := q_interval hJ hd he0 hεJ hεd
    have hu0 := um_pos m
    have hu1 : um m ≤ 1 := by linarith [um_le_half hm]
    set q := qq EB EA J with hqdef
    set N := Ntot q s Dl w m
    set N0 := N0f q s Dl w m
    have hq0' : 0 ≤ q := hq0.le
    have hq1' : q ≤ 1 := by have : q < 1/2 := hq; linarith
    have hqp1 : qp EB EA J ε ≤ 1 := by linarith
    have i0 : (⟨0, by omega⟩ : Fin m).val = 0 := rfl
    refine h3 ε he0 he1' P P0 hc hgap hW fp fs hfp0 hfp1 hfs0 hfs1 ?_ ?_
    · rw [omitW_eq_sum zc hinj P0.g hsupp fp]
      have e : ∀ x, fp (zc x) * ‖P0.g (zc x)‖ ^ 2 = mu q x * (if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ N0 *
          (1 - um m * (if x ⟨0, by omega⟩ = true then p 1 ⟨0, by omega⟩ else 1 - p 1 ⟨0, by omega⟩)) ^ (N - N0)) := by
        intro x
        rw [hmu x, hfp x, circProb_one ⟨0, by omega⟩ i0, mul_comm]
      simp_rw [e]
      exact U_bound hq0' hq1' ⟨0, by omega⟩ i0 (by linarith) hs1 hu0.le hu1 hqm0.le (hp 1 _).1 (hp 1 _).2 hqp1 N0 (N - N0)
    · intro j hj
      have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
      refine le_trans (Finset.inf'_le _ hj) ?_
      rw [omitW_eq_sum zc hinj P0.g hsupp (fs j)]
      by_cases hj0 : j = 0
      · subst hj0
        have e : ∀ x, fs 0 (zc x) * ‖P0.g (zc x)‖ ^ 2 = mu q x * (if x = (fun _ => false) then 0 else
            (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ N) := by
          intro x; rw [hmu x, hfs0' x, mul_comm]
        simp_rw [e]
        have := L0_bound hq0' hq1' ⟨0, by omega⟩ i0 (s := s) (u := um m) (by linarith) hs1 hu0.le hu1 N
        simpa [Lj] using this
      · have e : ∀ x, fs j (zc x) * ‖P0.g (zc x)‖ ^ 2 = mu q x * (if x = (fun _ => false) then 0 else
            (1 - circProb m j (p j) x) ^ N) := by
          intro x; rw [hmu x, hfsj j (by omega) hjm x, mul_comm]
        simp_rw [e]
        have := Lj_bound hq0' hq1' hjm hqm0.le hqmp hqp1 (p j) (hp j) N
        simpa [Lj, hj0, Pjr] using this
  · have hpos : 0 < min εs0 (min (J / 2) (dl EB EA / 4)) := lt_min h1 (lt_min hJ2 hd4)
    obtain ⟨D', hD'⟩ := Filter.eventually_atTop.mp (hV.eventually (Iic_mem_nhds hpos))
    exact ⟨D', fun d hd' => hD' d hd'⟩


/-- `pooling_threshold_model_s1` with hypothesis (e) discharged: the corrected angles `θ j r` are only
assumed to satisfy the energy/stationarity estimates `sin²(θ-θ_g) ≤ ε/Ω`, `|sin 2(θ-θ_g)| ≤ ε/Ω`
(for the coupling size `ε = ‖H-H⁰‖` at hand); the probabilities are `p j r = sin² θ j r`. -/
theorem pooling_threshold_angles_s1 {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s ≤ 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ Dl / 2) {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, sin (θ j r - thg EB EA J) ^ 2 ≤ ε / Om EB EA J) →
          (∀ j r, |sin (2 * (θ j r - thg EB EA J))| ≤ ε / Om EB EA J) →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        (∀ x, fp (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (N0f (qq EB EA J) s Dl w m) *
          (1 - circProb m 1 (fun r => sin (θ 1 r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (fun r => sin (θ j r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        0 < (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) ∧
          P.width * omitW fp P.g / (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ := pooling_threshold_model_s1 hJ hd hm hs hs1 hDl hw hρ hρD hV hVn
  refine ⟨εs, h0, h1, h2, h3, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc hgap hW zc hinj hsupp hmu θ ha hb fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
  have hεJ : ε < J := lt_of_le_of_lt he1 h2
  have hεd : ε < dl EB EA / 2 := lt_of_le_of_lt he1 h3
  exact hmain ε he0 he1 P P0 hc hgap hW zc hinj hsupp hmu (fun j r => sin (θ j r) ^ 2)
    (fun j r => (corrected_prob_mem hJ hd he0 hεJ hεd (ha j r) (hb j r)).2) fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj

/-- Finite-coupling pooling advantage with the angle estimates derived from single-site optimality
of each reoptimized angle (and radius `ρ = Δ_loc/2` fixed).  Remaining explicit hypotheses are the
ADAPT-trajectory structure (circuit shapes `hfp,hfs*`), the product configuration model of `g⁰`
(`zc`, `hsupp`, `hmu`), `Δ_loc ≤ Δ₀`, `W₀ ≤ m w_loc` (see `H2Traj.reference_spectrum`). -/
theorem pooling_threshold_optimal_s1 {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s ≤ 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < Dl / 2 ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε → Dl ≤ P0.gap → P0.width ≤ m * w →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, ∃ (v : ℝ → ℝ) (v' : ℝ), (∀ t, |v t| ≤ ε) ∧
            (∀ t, energy EB EA J (θ j r) + v (θ j r) ≤ energy EB EA J t + v t) ∧
            HasDerivAt v v' (θ j r) ∧ |v'| ≤ 2 * ε) →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        (∀ x, fp (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (N0f (qq EB EA J) s Dl w m) *
          (1 - circProb m 1 (fun r => sin (θ 1 r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (fun r => sin (θ j r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        0 < (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g) ∧
          P.width * omitW fp P.g / (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ :=
    pooling_threshold_angles_s1 hJ hd hm hs hs1 hDl hw (half_pos hDl) le_rfl hV hVn
  refine ⟨εs, h0, h1, h2, h3, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc hgap hW zc hinj hsupp hmu θ hopt
  refine hmain ε he0 he1 P P0 hc hgap hW zc hinj hsupp hmu θ ?_ ?_
  · intro j r
    obtain ⟨v, v', hv, hmin, hd', hb⟩ := hopt j r
    exact (site_angle_estimates hJ hd v hv hmin v' hd' hb).1
  · intro j r
    obtain ⟨v, v', hv, hmin, hd', hb⟩ := hopt j r
    exact (site_angle_estimates hJ hd v hv hmin v' hd' hb).2

end PoolLe


end Aux

section Site
open ASQCI.H2Pair ASQCI.H2Pert

namespace Prop2

variable {m : ℕ}

/-- single-site optimality of a corrected molecule, wired through `site_wire`. -/
lemma site_opt {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) {c ε : ℝ} {P P0 : Setting (Cfg m)}
    (hP0 : P0.H = H0 h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))
    (hc : Close P P0 ε) (r : Fin m) (φ : Fin m → ℝ)
    {B : Op (Cfg m)} (hBa : star B = -B) (hBn : ‖B‖ ≤ 1) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : TrajDerive.Acts B r σ)
    (hmin : ∀ t : ℝ, qf P.H (prodState φ) ≤ qf P.H (prodState (Function.update φ r t))) :
    ∃ (v : ℝ → ℝ) (v' : ℝ), (∀ t, |v t| ≤ ε) ∧
      (∀ t, energy EB EA J (φ r) + v (φ r) ≤ energy EB EA J t + v t) ∧
      HasDerivAt v v' (φ r) ∧ |v'| ≤ 2 * ε := by
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, σ = (s : ℂ) ∧ (s = 1 ∨ s = -1) := by
    rcases hσ with h | h
    · exact ⟨1, by simp [h], Or.inl rfl⟩
    · exact ⟨-1, by simp [h], Or.inr rfl⟩
  have hss : s * s = 1 := by rcases hs1 with h | h <;> simp [h]
  set B' : Op (Cfg m) := ((-s : ℝ) : ℂ) • B with hB'
  set A : Matrix (Cfg m) (Cfg m) ℂ := (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)).symm B' with hA
  have hAB : ∀ v, Matrix.toEuclideanLin A v = B' v := by
    intro v
    have e := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) A
    have : Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) A = B' := by simp [hA]
    rw [← e, this]; rfl
  have hB'n : ‖B'‖ ≤ 1 := by
    rw [hB', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have : |s| = 1 := by rcases hs1 with h | h <;> simp [h]
    rw [this, one_mul]; exact hBn
  have hA' : ∀ v : EuclideanSpace ℂ (Cfg m), ‖Matrix.toEuclideanLin A v‖ ≤ ‖v‖ := by
    intro v
    rw [hAB]
    exact (B'.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hB'n (norm_nonneg v))
  have hskew : ∀ u w : EuclideanSpace ℂ (Cfg m),
      inner ℂ (Matrix.toEuclideanLin A u) w = -inner ℂ u (Matrix.toEuclideanLin A w) := by
    intro u w
    rw [hAB, hAB, hB']
    simp only [smul_apply]
    rw [inner_smul_left, inner_smul_right]
    have h1 : inner ℂ (B u) w = - inner ℂ u (B w) := by
      have := ContinuousLinearMap.adjoint_inner_right B u w
      rw [← this, ← ContinuousLinearMap.star_eq_adjoint, hBa]
      simp
    rw [h1]
    simp
  set ψ : ℝ → EuclideanSpace ℂ (Cfg m) := fun t => prodState (Function.update φ r t) with hψ
  have hn : ∀ t, ‖ψ t‖ = 1 := fun t => norm_prodState _
  have hd : ∀ t, HasDerivAt ψ (Matrix.toEuclideanLin A (ψ t)) t := by
    intro t
    have hτ : HasDerivAt (fun t : ℝ => s * (φ r - t)) (-s) t := by
      simpa using ((hasDerivAt_id t).const_sub (φ r)).const_mul s
    have hF := PairExp.flow_hasDeriv hact s hs φ (s * (φ r - t))
    have h2 := hF.scomp t hτ
    have e1 : ((fun τ : ℝ => prodState (Function.update φ r (φ r - s * τ))) ∘
        fun t : ℝ => s * (φ r - t)) = ψ := by
      funext t'
      simp only [Function.comp, hψ]
      congr 2
      have : φ r - s * (s * (φ r - t')) = t' := by
        have : s * (s * (φ r - t')) = φ r - t' := by rw [← mul_assoc, hss, one_mul]
        linarith
      rw [this]
    rw [e1] at h2
    convert h2 using 1
    rw [hAB, hB']
    simp only [smul_apply]
    have e2 : ψ t = prodState (Function.update φ r (φ r - s * (s * (φ r - t)))) := by
      have : φ r - s * (s * (φ r - t)) = t := by
        have : s * (s * (φ r - t)) = φ r - t := by rw [← mul_assoc, hss, one_mul]
        linarith
      rw [this]
    rw [← e2]
    exact (Complex.coe_smul _ _).symm
  have hE0 : ∀ t, qf P0.H (ψ t) = energy EB EA J t +
      (∑ i ∈ univ.erase r, energy EB EA J (φ i) + c) := by
    intro t
    rw [hP0, qf_add, qf_smul_real, qf_one, hψ]
    simp only [norm_prodState, qf_H0_prodState chem]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ r), Function.update_self]
    have h3 : ∑ i ∈ univ.erase r, energy EB EA J (Function.update φ r t i)
        = ∑ i ∈ univ.erase r, energy EB EA J (φ i) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h3]; ring
  have hopt : ∀ t, qf P.H (ψ (φ r)) ≤ qf P.H (ψ t) := by
    intro t
    have : ψ (φ r) = prodState φ := by simp [hψ]
    rw [this]; exact hmin t
  have := H2Site.site_wire (EB := EB) (EA := EA) (J := J) (θ := φ r)
    (c := ∑ i ∈ univ.erase r, energy EB EA J (φ i) + c) hc A hA' hskew ψ hn hd hE0 hopt
  exact this

lemma circProb_congr {j : ℕ} {p p' : Fin m → ℝ} (h : ∀ r : Fin m, r.val < j → p r = p' r)
    (x : Fin m → Bool) : ASQCI.H2Group.circProb m j p x = ASQCI.H2Group.circProb m j p' x := by
  unfold ASQCI.H2Group.circProb
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  by_cases hr : r.val < j
  · simp [hr, h r hr]
  · simp [hr]

end Prop2

end Site

/-- seed probability `s = sin² θ_s` -/
noncomputable def sSeed (EB EA J : ℝ) : ℝ := Real.sin (H2Pair.ths EB EA J) ^ 2

/-- total budget and the split `N_0` (circuit `C_0`), `N_1 = N_tot - N_0` (circuit `C_1`), `0` otherwise -/
noncomputable def Ntot (EB EA J Dl w : ℝ) (m : ℕ) : ℕ :=
  H2Alloc.Ntot (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m
noncomputable def alloc (EB EA J Dl w : ℝ) (m : ℕ) : Fin (m + 1) → ℕ := fun i =>
  if i.val = 0 then H2Adv.N0f (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m
  else if i.val = 1 then Ntot EB EA J Dl w m - H2Adv.N0f (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m
  else 0

theorem prop2_closed {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w)
    {Vn : ℕ → ℝ → ℝ} (hV : ∀ m, Tendsto (Vn m) atTop (nhds 0)) (hVn : ∀ m d, 0 ≤ Vn m d) :
    -- the sufficient total budget is `O(2^m (m + log m))`
    Asymptotics.IsBigO atTop (fun m : ℕ => (Ntot EB EA J Dl w m : ℝ))
      (fun m : ℕ => (2 : ℝ) ^ m * ((m : ℝ) + Real.log m)) ∧
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      -- any chain Hamiltonian `H_m(d_ℓ) = c + Σ_r h^(r) + V` with `‖V‖ ≤ Vn m d` and a unique ground state
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        (∀ v : EuclideanSpace ℂ (Cfg m),
          ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ Vn m d * ‖v‖) →
      -- any run of Algorithm 2 (p = m) with the generalized singles/doubles pool from `|ψ_0⟩`
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      -- noiseless sampling of `C_0, …, C_m`
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      -- the advantage condition of Theorem 2 (eqn:h2-advantage-certificate) ...
      P.width * Shots.Mpool M (alloc EB EA J Dl w m) (S0 m) P.mu
        < P.gap * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, alloc EB EA J Dl w m i)) ∧
      -- ... and hence the advantage itself: lower expected energy than every single circuit `C_0, …, C_m`
      Shots.expect M (alloc EB EA J Dl w m) (fun ω => ES P.H (Shots.retained (S0 m) ω))
        < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            Shots.expect (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i)
              (fun ω => ES P.H (Shots.retained (S0 m) ω))) := by
  have hJ := chem.J_pos
  have hd := chem.dl_pos
  have hg := chem.thg_gt
  have hDl := chem.Dl_pos
  have hw := chem.w_pos
  have hs : 1 / 2 < sSeed EB EA J := H2Pair.seed_s hJ hd hg
  have hs1 : sSeed EB EA J ≤ 1 := by unfold sSeed; exact Real.sin_sq_le_one _
  have hq := H2Pair.q_mem hJ hd
  refine ⟨?_, ?_⟩
  · have := ASQCI.H2Asymptotics.ntot_isBigO hq.1 hq.2 hs hs1 hw hDl
    refine this.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    show _ = ((H2Alloc.Ntot (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m : ℕ) : ℝ)
    rw [H2Prop2.Ntot_eq hm]; rfl
  · intro m hm
    have hm0 : 0 < m := by omega
    obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ :=
      PoolLe.pooling_threshold_optimal_s1 (EB := EB) (EA := EA) (J := J) hJ hd hm hs hs1 hDl hw (hV m) (hVn m)
    -- selection radius
    set G : ℝ := 2 * H2Pair.Om EB EA J * Real.sin (2 * (H2Pair.ths EB EA J - H2Pair.thg EB EA J)) with hG
    have hGs : 2 * H2Pair.dl EB EA < G := H2Pair.seed_G hJ hd hg
    have hsel : H2Traj.gradLoc EB EA J (⟨0, hm0⟩ : Fin m) (H2Traj.phi0 EB EA J (⟨0, hm0⟩ : Fin m)) = G := by
      rw [H2Traj.gradLoc_eq hJ hd]; simp [H2Traj.phi0, hG]
    set ε1 : ℝ := min εs (min ((G - 2 * H2Pair.dl EB EA) / 5) (H2Pair.dl EB EA / 4)) with hε1
    have hε1pos : 0 < ε1 := lt_min h0 (lt_min (by linarith) (by linarith))
    obtain ⟨D, hD'⟩ := ((hV m).eventually (Iic_mem_nhds hε1pos)).exists_forall_of_atTop
    refine ⟨D, fun d hdd => ?_⟩
    intro P _inst c hVc Λ R hC0 hGO M hM hMn
    have hεε1 : Vn m d ≤ ε1 := hD' d hdd
    have hε0 : 0 ≤ Vn m d := hVn m d
    have hεεs : Vn m d ≤ εs := hεε1.trans (min_le_left _ _)
    have hεa : Vn m d ≤ (G - 2 * H2Pair.dl EB EA) / 5 := hεε1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεb : Vn m d ≤ H2Pair.dl EB EA / 4 := hεε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hε1' : 4 * Vn m d < H2Traj.gradLoc EB EA J (⟨0, hm0⟩ : Fin m)
        (H2Traj.phi0 EB EA J (⟨0, hm0⟩ : Fin m)) - 2 * H2Pair.dl EB EA := by
      rw [hsel]; linarith
    have hε2 : 3 * Vn m d < H2Pair.dl EB EA := by linarith
    -- reference Hamiltonian
    obtain ⟨P0, hP0H, hP0E, hgap, hwid, hP0nm, hmuP0, hsupp0⟩ := exists_setting_H0 (m := m) chem c
    have hClose : ASQCI.H2Pert.Close P P0 (Vn m d) := by
      intro v
      have e : P.H - P0.H = P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) := by
        rw [hP0H]; abel
      rw [e]; exact hVc v
    -- derived trajectory
    obtain ⟨ord, φ, hinj, hord0, htraj⟩ :=
      TrajDerive.trajectory_derived chem hm0 hVc hε0 hε1' hε2 R hC0 hGO
    let σ : Fin m ≃ Fin m := Equiv.ofBijective ord (Finite.injective_iff_bijective.mp hinj)
    have hσ : ∀ r, σ r = ord r := fun r => rfl
    have h0σ : σ ⟨0, hm0⟩ = ⟨0, hm0⟩ := hord0
    have hφoff : ∀ j ≤ m, ∀ r : Fin m, r ∉ (σ : Fin m → Fin m) '' {i : Fin m | i.val < j} →
        φ j r = phiInit EB EA J r := fun j hj r hr => (htraj j hj).2.1 r hr
    have hM' : ∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖prodState (φ i.val) z‖ ^ 2 := by
      intro i z
      rw [hM i z, (htraj i.val (by omega)).1]
    have hNN : H2Adv.N0f (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m ≤
        H2Alloc.Ntot (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m :=
      (AllocLe.round_exponent_s1 hq.1 hq.2 hs hs1 (H2Alloc.um_pos m) (H2Alloc.um_le_half hm) _).1
    obtain ⟨fp, fs, hfp01, hfs01, hMp, hsumj, hfp, hfs0, hfsj⟩ :=
      SamplingBridge.sampling_bridge hm P σ h0σ φ hφoff M hM' (s := sSeed EB EA J) rfl hNN
        (alloc EB EA J Dl w m) (by simp [alloc]) (by simp [alloc, Ntot]) (by
          intro i hi0 hi1; simp [alloc, hi0, hi1])
    -- angles of the circuits (uncorrected molecules are irrelevant to the circuit forms)
    let θ : ℕ → Fin m → ℝ := fun j r => if r.val < j ∧ j ≤ m then φ j (σ r) else H2Pair.thg EB EA J
    have hθc : ∀ j r, r.val < j → j ≤ m → θ j r = φ j (σ r) := by
      intro j r hr hj; simp [θ, hr, hj]
    have hopt : ∀ j r, ∃ (v : ℝ → ℝ) (v' : ℝ), (∀ t, |v t| ≤ Vn m d) ∧
        (∀ t, H2Pair.energy EB EA J (θ j r) + v (θ j r) ≤ H2Pair.energy EB EA J t + v t) ∧
        HasDerivAt v v' (θ j r) ∧ |v'| ≤ 2 * Vn m d := by
      intro j r
      by_cases hc : r.val < j ∧ j ≤ m
      · rw [hθc j r hc.1 hc.2]
        have hmem : σ r ∈ ord '' {i : Fin m | i.val < j} := ⟨r, hc.1, rfl⟩
        obtain ⟨σ0, hσ0, hact⟩ := TrajDerive.pair_acts (σ r)
        have hmin := (htraj j hc.2).2.2 (σ r) hmem
        obtain ⟨hBa, hBn⟩ := pool_antiherm (gen_pairWord_mem_pool (σ r))
        exact Prop2.site_opt chem hP0H hClose (σ r) (φ j) hBa hBn hσ0 hact hmin
      · have hθe : θ j r = H2Pair.thg EB EA J := by simp [θ, hc]
        rw [hθe]
        refine ⟨fun _ => 0, 0, fun t => by simpa using hε0, fun t => ?_, hasDerivAt_const _ _, by simpa using hε0⟩
        have e1 := H2Pair.energy_above_ground (J := J) (EB := EB) (EA := EA) hJ hd t
        have e2 := H2Pair.energy_above_ground (J := J) (EB := EB) (EA := EA) hJ hd (H2Pair.thg EB EA J)
        have hO := H2Pair.Om_pos (EB := EB) (EA := EA) hJ
        simp only [sub_self, Real.sin_zero] at e2
        have : 0 ≤ 2 * H2Pair.Om EB EA J * Real.sin (t - H2Pair.thg EB EA J) ^ 2 := by positivity
        simp only [add_zero]
        linarith
    -- configuration model of the reference ground state, in relabelled coordinates
    have hsupp' : ∀ z, z ∉ Set.range (SamplingBridge.zcr σ) → P0.g z = 0 := by
      intro z hz; apply hsupp0; rwa [← SamplingBridge.range_zcr σ]
    have hmu' : ∀ x : Fin m → Bool, ‖P0.g (SamplingBridge.zcr σ x)‖ ^ 2 = H2Group.mu (H2Adv.qq EB EA J) x := by
      intro x
      rw [hP0nm, SamplingBridge.norm_sq_prodState_zcr]
      unfold H2Group.mu
      apply Finset.prod_congr rfl
      intro r _
      by_cases hx : x r = true
      · simp [hx, H2Adv.qq]
      · simp [hx, H2Adv.qq, Real.cos_sq']
    have hfp' : ∀ x, fp (SamplingBridge.zcr σ x) = if x = (fun _ => false) then 0 else
        (1 - H2Group.circ0 ⟨0, by omega⟩ (sSeed EB EA J) (H2Alloc.um m) x) ^
          (H2Adv.N0f (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m) *
        (1 - H2Group.circProb m 1 (fun r => Real.sin (θ 1 r) ^ 2) x) ^
          (H2Alloc.Ntot (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m -
            H2Adv.N0f (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m) := by
      intro x
      rw [hfp x]
      rw [Prop2.circProb_congr (p' := fun r => Real.sin (θ 1 r) ^ 2) (fun r hr => by
        rw [hθc 1 r hr (by omega)])]
    have hfsj' : ∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (SamplingBridge.zcr σ x) = if x = (fun _ => false) then 0 else
        (1 - H2Group.circProb m j (fun r => Real.sin (θ j r) ^ 2) x) ^
          (H2Alloc.Ntot (H2Adv.qq EB EA J) (sSeed EB EA J) Dl w m) := by
      intro j hj1 hjm x
      rw [hfsj j hj1 hjm x]
      rw [Prop2.circProb_congr (p' := fun r => Real.sin (θ j r) ^ 2) (fun r hr => by
        rw [hθc j r hr hjm])]
    obtain ⟨hpos, hratio⟩ := hmain (Vn m d) hε0 hεεs P P0 hClose hgap hwid (SamplingBridge.zcr σ)
      (SamplingBridge.zcr_injective σ) hsupp' hmu' θ hopt fp fs (fun z => (hfp01 z).1)
      (fun z => (hfp01 z).2) (fun j z => (hfs01 j z).1) (fun j z => (hfs01 j z).2) hfp' hfs0 hfsj'
    -- the advantage condition
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
        ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, alloc EB EA J Dl w m i)) =
        (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => ASQCI.H2Pert.omitW (fs j) P.g) := by
      apply le_antisymm
      · apply Finset.le_inf'
        intro j hj
        have hj' : j < m + 1 := Finset.mem_range.mp hj
        calc _ ≤ ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M ⟨j, hj'⟩ z) ^ (∑ i, alloc EB EA J Dl w m i) :=
              Finset.inf'_le _ (Finset.mem_univ (⟨j, hj'⟩ : Fin (m + 1)))
          _ = _ := hsumj ⟨j, hj'⟩
      · apply Finset.le_inf'
        intro j _
        rw [hsumj j]
        exact Finset.inf'_le _ (Finset.mem_range.mpr j.2)
    have hcond : P.width * Shots.Mpool M (alloc EB EA J Dl w m) (S0 m) P.mu
        < P.gap * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, alloc EB EA J Dl w m i)) := by
      rw [hinf, hMp]
      exact (div_lt_one (mul_pos P.gap_pos hpos)).mp hratio
    exact ⟨hcond, Advantage.theorem2_min P M (alloc EB EA J Dl w m)
      ⟨zc (fun _ => false), by simp [S0]⟩ hcond⟩

end H2C
end ASQCI
