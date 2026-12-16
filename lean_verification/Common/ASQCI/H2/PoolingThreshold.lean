import Mathlib
import ASQCI.Core.Setting
import ASQCI.H2.PairBlock
import ASQCI.H2.Allocation
import ASQCI.H2.Perturbation

/-!
# H2 chain: finite-coupling pooling threshold (Appendix C.2)

Defines the explicit bounds `U(ε)`, `L_j(ε)` and the sufficient ratio `F(ε)`, and proves the
finite-coupling threshold of Proposition `prop:h2-pooling-advantage`: a radius `ε*` such that the
ratio `W M_pool / (Δ min_j M_j^single)` is `< 1` for all `‖H - H⁰‖ ≤ ε ≤ ε*`.
-/

open Real Filter Topology ASQCI.H2Pair ASQCI.H2Alloc ASQCI.H2Pert

namespace ASQCI
namespace H2Adv

/-- `q = sin² θ_g`. -/
noncomputable def qq (EB EA J : ℝ) : ℝ := sin (thg EB EA J) ^ 2

/-- `b_m = (1-q) - (1-q)^m`. -/
noncomputable def bmf (q : ℝ) (m : ℕ) : ℝ := (1 - q) - (1 - q) ^ m

/-- pooled upper bound `U(ε)` (eqn:h2-reference-pool-upper), `u = 2^{-(m-1)}`. -/
noncomputable def Uf (EB EA J : ℝ) (m N0 N1 : ℕ) (s u ε : ℝ) : ℝ :=
  qq EB EA J * (1 - s * u) ^ N0 * (1 - qm EB EA J ε * u) ^ N1 +
  bmf (qq EB EA J) m * (1 - (1 - s) * u) ^ N0 * (1 - (1 - qp EB EA J ε) * u) ^ N1

/-- `w_{jr}` -/
noncomputable def wjr (q : ℝ) (m j r : ℕ) : ℝ :=
  (j.choose r : ℝ) * q ^ r * (1 - q) ^ (j - r) - (if r = 0 then (1 - q) ^ m else 0)

/-- `P⁺_{jr} = 2^{j-m} q_+^r (1-q_-)^{j-r}` -/
noncomputable def Pjr (m j r : ℕ) (a b : ℝ) : ℝ := (2:ℝ) ^ j / 2 ^ m * a ^ r * (1 - b) ^ (j - r)

/-- `L_j(ε)` (eqn:h2-reference-single-lower), `L_0` with the seed `s`. -/
noncomputable def Lj (EB EA J : ℝ) (m N : ℕ) (s u : ℝ) (j : ℕ) (ε : ℝ) : ℝ :=
  if j = 0 then
    qq EB EA J * (1 - s * u) ^ N + bmf (qq EB EA J) m * (1 - (1 - s) * u) ^ N
  else
    ∑ r ∈ Finset.range (j + 1), wjr (qq EB EA J) m j r *
      (1 - Pjr m j r (qp EB EA J ε) (qm EB EA J ε)) ^ N

/-- `L(ε) = min_{0≤j≤m} L_j(ε)`. -/
noncomputable def Lmin (EB EA J : ℝ) (m N : ℕ) (s u ε : ℝ) : ℝ :=
  (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => Lj EB EA J m N s u j ε)

lemma cont_inf' {f : ℕ → ℝ → ℝ} {x : ℝ} (S : Finset ℕ) (hS : S.Nonempty)
    (hf : ∀ i ∈ S, ContinuousAt (f i) x) :
    ContinuousAt (fun y => S.inf' hS (fun i => f i y)) x := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a S ha hS ih =>
    have e : ∀ y, (Finset.cons a S ha).inf' (Finset.cons_nonempty ha) (fun i => f i y)
        = min (f a y) (S.inf' hS (fun i => f i y)) := fun y => by
      rw [Finset.inf'_cons hS]
    simp only [e]
    exact (hf a (by simp)).min (ih fun i hi => hf i (by simp [hi]))


noncomputable def tf (Dl ε : ℝ) : ℝ := ε / (Dl - ε)

/-- The explicit sufficient ratio `F(ε)`. -/
noncomputable def Ffun (EB EA J : ℝ) (m N0 N1 : ℕ) (s u w Dl ε : ℝ) : ℝ :=
  (m * w + 2 * ε) * (Real.sqrt (Uf EB EA J m N0 N1 s u ε) + tf Dl ε) ^ 2 /
    ((Dl - 2 * ε) * (max (Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2)

lemma cont_qm (EB EA J : ℝ) : Continuous (qm EB EA J) := by
  unfold qm dth; fun_prop

lemma cont_qp (EB EA J : ℝ) : Continuous (qp EB EA J) := by
  unfold qp dth; fun_prop

lemma cont_Uf (EB EA J : ℝ) (m N0 N1 : ℕ) (s u : ℝ) : Continuous (Uf EB EA J m N0 N1 s u) := by
  have := cont_qm EB EA J
  have := cont_qp EB EA J
  unfold Uf; fun_prop

lemma cont_Lj (EB EA J : ℝ) (m N : ℕ) (s u : ℝ) (j : ℕ) : Continuous (Lj EB EA J m N s u j) := by
  have := cont_qm EB EA J
  have := cont_qp EB EA J
  unfold Lj Pjr
  split_ifs
  · fun_prop
  · fun_prop

lemma contAt_Lmin (EB EA J : ℝ) (m N : ℕ) (s u : ℝ) (x : ℝ) :
    ContinuousAt (Lmin EB EA J m N s u) x :=
  cont_inf' (f := fun j y => Lj EB EA J m N s u j y) _ _ (fun j _ => (cont_Lj EB EA J m N s u j).continuousAt)


lemma qm_zero (EB EA J : ℝ) : qm EB EA J 0 = qq EB EA J := by simp [qm, dth, qq]
lemma qp_zero (EB EA J : ℝ) : qp EB EA J 0 = qq EB EA J := by simp [qp, dth, qq]

lemma bm_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ bmf q m := by
  unfold bmf
  have : (1 - q) ^ m ≤ (1 - q) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hm
  linarith

lemma bm_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    (1 - q) * q ^ (m - 1) ≤ bmf q m := by
  unfold bmf
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hk : 1 ≤ k := by omega
  have h : (1 - q) ^ k + q ^ k ≤ 1 := by
    have h1 : (1 - q) ^ k ≤ (1 - q) := by
      simpa using pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - q) (by linarith) hk
    have h2 : q ^ k ≤ q := by
      simpa using pow_le_pow_of_le_one hq0 hq1 hk
    linarith
  have : (1 - q) * q ^ k ≤ (1 - q) - (1 - q) ^ (k + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - q) k]
  exact this


section zero
variable {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA)
include hJ hd

theorem Uf_zero_le {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s < 1) (N : ℕ) :
    Uf EB EA J m ⌊lam (qq EB EA J) s (um m) * N + 1/2⌋₊ (N - ⌊lam (qq EB EA J) s (um m) * N + 1/2⌋₊)
        s (um m) 0 ≤ Real.exp (-(N * gam (qq EB EA J) s (um m)) + amax (um m)) := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  obtain ⟨h1, h2⟩ := pooled_bound hq'.1 hq'.2 hs hs1 (um_pos m) (um_le_half hm) N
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


theorem Lmin_zero_ge {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s < 1) (N : ℕ) :
    (qq EB EA J) ^ m * Real.exp (-(N * bet (qq EB EA J) s (um m))) ≤
      Lmin EB EA J m N s (um m) 0 := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  obtain ⟨hs1', hs2'⟩ := single_bound hq'.1 hq'.2 hs hs1 m hm N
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
      have b1 : (2:ℝ) ^ j / 2 ^ m * q ^ r ≤ 1 := (mul_le_of_le_one_left a5 a1).trans a2
      exact (mul_le_of_le_one_left a6 b1).trans a3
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


/-- the number of shots at depth 0 and 1 (rounded allocation). -/
noncomputable def N0f (q s Dl w : ℝ) (m : ℕ) : ℕ := ⌊lam q s (um m) * (Ntot q s Dl w m : ℕ) + 1/2⌋₊

theorem Ffun_zero {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ}
    (hDl : 0 < Dl) (hw : 0 < w) :
    Ffun EB EA J m (N0f (qq EB EA J) s Dl w m)
      (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m) s (um m) w Dl 0 ≤ 1 / 2 ∧
    0 < Lmin EB EA J m (Ntot (qq EB EA J) s Dl w m) s (um m) 0 := by
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hq' : 0 < qq EB EA J ∧ qq EB EA J < 1/2 := ⟨hq0, hq⟩
  set N := Ntot (qq EB EA J) s Dl w m with hN
  have hNN : N0f (qq EB EA J) s Dl w m ≤ N := (round_exponent hq'.1 hq'.2 hs hs1 (um_pos m) (um_le_half hm) N).1
  have hsum : N0f (qq EB EA J) s Dl w m + (N - N0f (qq EB EA J) s Dl w m) = N := by omega
  have hU := Uf_zero_le hJ hd hm hs hs1 N
  have hL := Lmin_zero_ge hJ hd hm hs hs1 N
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
  have := ratio_le_half hq'.1 hq'.2 hs hs1 hDl hw m hm le_rfl (by positivity) le_rfl hU0
    hU hL
  simpa using this


end zero

lemma contAt_tf {Dl : ℝ} (hDl : 0 < Dl) : ContinuousAt (tf Dl) 0 := by
  unfold tf
  have h : Dl - (0:ℝ) ≠ 0 := by rw [sub_zero]; exact hDl.ne'
  exact ContinuousAt.div (continuousAt_id (x := (0:ℝ))) ((continuousAt_const (y := Dl)).sub (continuousAt_id (x := (0:ℝ)))) h

theorem Ffun_contAt (EB EA J : ℝ) (m N0 N1 : ℕ) (s u w Dl : ℝ) (hDl : 0 < Dl)
    (hL : 0 < Lmin EB EA J m (N0 + N1) s u 0) :
    ContinuousAt (Ffun EB EA J m N0 N1 s u w Dl) 0 := by
  have ht := contAt_tf hDl
  have hU := (cont_Uf EB EA J m N0 N1 s u).continuousAt (x := 0)
  have hLm := contAt_Lmin EB EA J m (N0 + N1) s u 0
  have hsU : ContinuousAt (fun ε => Real.sqrt (Uf EB EA J m N0 N1 s u ε)) 0 :=
    Real.continuous_sqrt.continuousAt.comp hU
  have hsL : ContinuousAt (fun ε => Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε)) 0 :=
    Real.continuous_sqrt.continuousAt.comp hLm
  have hs1 : ContinuousAt (fun ε => Real.sqrt (1 - tf Dl ε ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (ht.pow 2))
  have hin : ContinuousAt (fun ε => Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0 := (hs1.mul hsL).sub ht
  have hmx := hin.max (continuousAt_const (y := (0:ℝ)))
  have hnum : ContinuousAt (fun ε => (m * w + 2 * ε) * (Real.sqrt (Uf EB EA J m N0 N1 s u ε) + tf Dl ε) ^ 2) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul ((hsU.add ht).pow 2)
  have hden : ContinuousAt (fun ε => (Dl - 2 * ε) * (max (Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul (hmx.pow 2)
  refine ContinuousAt.div hnum hden ?_
  have h0 : tf Dl 0 = 0 := by simp [tf]
  have e : (Dl - 2 * (0:ℝ)) * (max (Real.sqrt (1 - tf Dl 0 ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u 0) - tf Dl 0) 0) ^ 2 =
      Dl * Lmin EB EA J m (N0 + N1) s u 0 := by
    rw [h0, show (1:ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one, one_mul, sub_zero,
      max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hL.le]; ring
  have hne : (Dl - 2 * (0:ℝ)) * (max (Real.sqrt (1 - tf Dl 0 ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u 0) - tf Dl 0) 0) ^ 2 ≠ 0 := by
    rw [e]; exact (mul_pos hDl hL).ne'
  exact hne


/-- continuity-based threshold: both `F < 1` and `0 < G` hold on `[0, ε*]`, and `‖V(d)‖ ≤ ε*` for large `d`. -/
theorem exists_thr {F G : ℝ → ℝ} (hF : ContinuousWithinAt F (Set.Ici 0) 0) (h0 : F 0 < 1)
    (hG : ContinuousWithinAt G (Set.Ici 0) 0) (hG0 : 0 < G 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Vn : ℝ → ℝ} (hV : Tendsto Vn atTop (𝓝 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < ρ ∧ (∀ ε, 0 ≤ ε → ε ≤ εs → F ε < 1 ∧ 0 < G ε) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  have hF3 : ContinuousWithinAt (fun ε => max (F ε) (1 - G ε / G 0)) (Set.Ici 0) 0 :=
    hF.max (continuousWithinAt_const.sub (hG.div_const _))
  have h30 : max (F 0) (1 - G 0 / G 0) < 1 := by
    rw [div_self hG0.ne']; simp [h0]
  obtain ⟨εs, h1, h2, h3, D, hD⟩ := exists_dl_star hF3 h30 hρ hV hVn
  refine ⟨εs, h1, h2, fun ε he0 he1 => ?_, D, fun d hd => (hD d hd).1⟩
  have := h3 ε he0 he1
  have hF' : F ε < 1 := lt_of_le_of_lt (le_max_left _ _) this
  have hG' : 1 - G ε / G 0 < 1 := lt_of_le_of_lt (le_max_right _ _) this
  refine ⟨hF', ?_⟩
  have : 0 < G ε / G 0 := by linarith
  exact (div_pos_iff_of_pos_right hG0).mp this


/-- denominator of `F`. -/
noncomputable def Gf (EB EA J : ℝ) (m N0 N1 : ℕ) (s u Dl ε : ℝ) : ℝ :=
  (Dl - 2 * ε) * (max (Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0) ^ 2

theorem Gf_contAt (EB EA J : ℝ) (m N0 N1 : ℕ) (s u Dl : ℝ) (hDl : 0 < Dl)
    (hL : 0 < Lmin EB EA J m (N0 + N1) s u 0) :
    ContinuousAt (Gf EB EA J m N0 N1 s u Dl) 0 ∧ 0 < Gf EB EA J m N0 N1 s u Dl 0 := by
  have ht := contAt_tf hDl
  have hLm := contAt_Lmin EB EA J m (N0 + N1) s u 0
  have hsL : ContinuousAt (fun ε => Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε)) 0 :=
    Real.continuous_sqrt.continuousAt.comp hLm
  have hs1 : ContinuousAt (fun ε => Real.sqrt (1 - tf Dl ε ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (ht.pow 2))
  have hin : ContinuousAt (fun ε => Real.sqrt (1 - tf Dl ε ^ 2) *
      Real.sqrt (Lmin EB EA J m (N0 + N1) s u ε) - tf Dl ε) 0 := (hs1.mul hsL).sub ht
  have hmx := hin.max (continuousAt_const (y := (0:ℝ)))
  refine ⟨(continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul (hmx.pow 2), ?_⟩
  have h0 : tf Dl 0 = 0 := by simp [tf]
  have e : Gf EB EA J m N0 N1 s u Dl 0 = Dl * Lmin EB EA J m (N0 + N1) s u 0 := by
    unfold Gf
    rw [h0, show (1:ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one, one_mul, sub_zero,
      max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hL.le]; ring
  rw [e]; exact mul_pos hDl hL

lemma Ffun_eq (EB EA J : ℝ) (m N0 N1 : ℕ) (s u w Dl ε : ℝ) :
    Ffun EB EA J m N0 N1 s u w Dl ε = (m * w + 2 * ε) * (Real.sqrt (Uf EB EA J m N0 N1 s u ε) + tf Dl ε) ^ 2 /
      Gf EB EA J m N0 N1 s u Dl ε := rfl


section chain
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]

theorem ratio_le_F (EB EA J : ℝ) (m N0 N1 : ℕ) (s u w Dl ε : ℝ) {P P0 : Setting Z}
    (hc : Close P P0 ε) (hε0 : 0 ≤ ε) (hεD : 2 * ε < Dl) (hDl : Dl ≤ P0.gap)
    (hW0 : P0.width ≤ m * w)
    (hG : 0 < Gf EB EA J m N0 N1 s u Dl ε)
    (fp : Z → ℝ) (fs : ℕ → Z → ℝ)
    (hfp0 : ∀ z, 0 ≤ fp z) (hfp1 : ∀ z, fp z ≤ 1)
    (hfs0 : ∀ j z, 0 ≤ fs j z) (hfs1 : ∀ j z, fs j z ≤ 1)
    (hU : omitW fp P0.g ≤ Uf EB EA J m N0 N1 s u ε)
    (hL : ∀ j ∈ Finset.range (m + 1), Lmin EB EA J m (N0 + N1) s u ε ≤ omitW (fs j) P0.g) :
    P.width * omitW fp P.g /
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
  rw [Ffun_eq]
  unfold Gf at hG ⊢
  exact ratio_le hWu hΔl hDl0 hMp0 hMp hMs hMl P.width_pos.le


/-- **Finite-coupling threshold** (Prop. h2-pooling-advantage, finite-coupling step).
Given the pair-block data (`J>0`, `δ>0`), `q = sin²θ_g`, seed `s ∈ (1/2,1)`, the shot budget `N_tot`
and rounded split `N0 + N1 = N_tot`, there is `ε* ∈ (0,ρ)` such that for every perturbation
`‖H - H⁰‖ ≤ ε ≤ ε*` and every pair of no-hit functions whose reference omitted weights obey the
group bounds `U(ε)`, `L(ε)`, the ratio `W M_pool/(Δ min_j M_j^single) < 1`; and `‖V(d)‖ ≤ ε*`
for all large `d`. -/
theorem pooling_threshold {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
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
        P.width * omitW fp P.g /
          (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  set q := qq EB EA J
  set N := Ntot q s Dl w m
  set N0 := N0f q s Dl w m
  obtain ⟨hq0, hq⟩ := q_mem hJ hd
  have hNN : N0 ≤ N := (round_exponent hq0 hq hs hs1 (um_pos m) (um_le_half hm) N).1
  have hsum : N0 + (N - N0) = N := by omega
  obtain ⟨hF0, hL0⟩ := Ffun_zero hJ hd hm hs hs1 hDl hw
  have hL0' : 0 < Lmin EB EA J m (N0 + (N - N0)) s (um m) 0 := by rw [hsum]; exact hL0
  obtain ⟨hGc, hG0⟩ := Gf_contAt EB EA J m N0 (N - N0) s (um m) Dl hDl hL0'
  have hFc := Ffun_contAt EB EA J m N0 (N - N0) s (um m) w Dl hDl hL0'
  obtain ⟨εs, h1, h2, h3, D, hD⟩ := exists_thr (F := Ffun EB EA J m N0 (N - N0) s (um m) w Dl)
    (G := Gf EB EA J m N0 (N - N0) s (um m) Dl) hFc.continuousWithinAt (by linarith)
    hGc.continuousWithinAt hG0 hρ hV hVn
  refine ⟨εs, h1, h2, fun ε he0 he1 Z _ _ _ P P0 hc hgap hW fp fs a b c d hU hL => ?_, D, hD⟩
  obtain ⟨hFlt, hGpos⟩ := h3 ε he0 he1
  have := ratio_le_F EB EA J m N0 (N - N0) s (um m) w Dl ε hc he0 (by linarith) hgap hW hGpos fp fs
    a b c d hU (by rw [hsum]; exact hL)
  exact lt_of_le_of_lt this hFlt

end chain
end H2Adv
end ASQCI
