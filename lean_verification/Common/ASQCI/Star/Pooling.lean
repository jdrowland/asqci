import Mathlib

namespace ASQCI
namespace StarPooling
open Finset

noncomputable section

/-! # Pooled versus single-depth miss probabilities for the star family (paper App. C.1)

Real-analysis core of Proposition 1: the secular roots `x_j`, the ADAPT states' leaf probabilities
`q_j`, and the bound `W · M_pool ≤ (1/2) Δ · M_j^single` for the paper's shot budget
(`star_pooling_advantage`), together with the `N_tot = O(n³ log n)` estimate. -/

/-- hub-leaf data of the star family, p leaves, D = 8p. -/
def D (p : ℕ) : ℝ := 8 * p
def d (p : ℕ) (i : ℕ) : ℝ := if i = 1 then D p else 1
def t (p : ℕ) (i : ℕ) : ℝ := if i = 1 then 1 else 1 - (i : ℝ) / (2 * p)

/-- x_j are positive roots of the secular equation for `1 ≤ j ≤ p`. -/
def Sec (p : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ j ∈ Icc 1 p, 0 < x j ∧ x j = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + x j)

def S2 (p : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + x j) ^ 2
/-- α_j² -/
def alphaSq (p : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ := 1 / (1 + S2 p x j)
/-- q_j(z_i) = |<z_i|ψ_j>|² -/
def q (p : ℕ) (x : ℕ → ℝ) (j i : ℕ) : ℝ :=
  if i ∈ Icc 1 j then alphaSq p x j * (t p i ^ 2 / (d p i + x j) ^ 2) else 0
def rho (p : ℕ) (y : ℝ) : ℝ := y / (1 + y) + (1 - D p) / ((D p + y) ^ 2 * (1 + y))
def rr (p : ℕ) (x : ℕ → ℝ) : ℝ := q p x p 1
def eta (p : ℕ) : ℝ := 1 / (20 * p * D p ^ 2)

variable {p : ℕ} {x : ℕ → ℝ}

lemma D_ge (hp : 2 ≤ p) : 16 ≤ D p := by
  unfold D; have : (2:ℝ) ≤ p := by exact_mod_cast hp
  linarith

lemma t_bounds (hp : 2 ≤ p) {i : ℕ} (hi : i ∈ Icc 1 p) : 1/2 ≤ t p i ∧ t p i ≤ 1 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [mem_Icc] at hi
  unfold t
  split_ifs with h
  · norm_num
  · have hi' : (i:ℝ) ≤ p := by exact_mod_cast hi.2
    have h0 : (0:ℝ) ≤ i := by positivity
    have : (i:ℝ) / (2 * p) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : 0 ≤ (i:ℝ) / (2 * p) := by positivity
    constructor <;> linarith

lemma d_ge (hp : 2 ≤ p) (i : ℕ) : 1 ≤ d p i := by
  unfold d; split_ifs
  · linarith [D_ge hp]
  · exact le_refl _

lemma t_sq_le (hp : 2 ≤ p) {i : ℕ} (hi : i ∈ Icc 1 p) : t p i ^ 2 ≤ 1 := by
  have := t_bounds hp hi
  nlinarith [this.1, this.2]

lemma t_sq_pos (hp : 2 ≤ p) {i : ℕ} (hi : i ∈ Icc 1 p) : 0 < t p i ^ 2 := by
  have := t_bounds hp hi
  nlinarith [this.1, this.2]

lemma Icc_sub {j : ℕ} (hj : j ∈ Icc 1 p) {i : ℕ} (hi : i ∈ Icc 1 j) : i ∈ Icc 1 p := by
  rw [mem_Icc] at *; omega

/-- x_j (1 + x_j) ≤ j, hence x_j ≤ √j ≤ √p. -/
lemma x_mul_le (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    x j * (1 + x j) ≤ j := by
  obtain ⟨hx0, hx⟩ := hs j hj
  have h1 : x j ≤ ∑ i ∈ Icc 1 j, (1 / (1 + x j)) := by
    calc x j = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + x j) := hx
      _ ≤ ∑ i ∈ Icc 1 j, (1 / (1 + x j)) := by
        apply sum_le_sum
        intro i hi
        have hip := Icc_sub hj hi
        have := t_sq_le hp hip
        have := d_ge hp i
        have hpos : 0 < 1 + x j := by linarith
        calc t p i ^ 2 / (d p i + x j) ≤ 1 / (d p i + x j) := by
              apply div_le_div_of_nonneg_right ‹t p i ^ 2 ≤ 1› (by linarith)
          _ ≤ 1 / (1 + x j) := by
              apply one_div_le_one_div_of_le hpos; linarith
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
  have hpos : 0 < 1 + x j := by linarith
  rw [mul_one_div, le_div_iff₀ hpos] at h1
  linarith

lemma x_le_sqrt (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    x j ≤ Real.sqrt p := by
  have h := x_mul_le hp hs hj
  have hx0 := (hs j hj).1
  have hjp : (j:ℝ) ≤ p := by exact_mod_cast (mem_Icc.1 hj).2
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma S2_le (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    S2 p x j ≤ x j / (1 + x j) := by
  obtain ⟨hx0, hx⟩ := hs j hj
  have hpos : 0 < 1 + x j := by linarith
  calc S2 p x j ≤ ∑ i ∈ Icc 1 j, (t p i ^ 2 / (d p i + x j)) / (1 + x j) := by
        apply sum_le_sum
        intro i hi
        have := d_ge hp i
        have hd : 0 < d p i + x j := by linarith
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := t_sq_le hp (Icc_sub hj hi)
        have h0 : 0 ≤ t p i ^ 2 := sq_nonneg _
        have : t p i ^ 2 * ((d p i + x j) * (1 + x j)) ≤ t p i ^ 2 * (d p i + x j) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ h0; nlinarith
        linarith
    _ = x j / (1 + x j) := by rw [← sum_div, ← hx]

lemma alphaSq_bounds (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    1/2 ≤ alphaSq p x j ∧ alphaSq p x j ≤ 1 := by
  have hx0 := (hs j hj).1
  have h1 := S2_le hp hs hj
  have hS0 : 0 ≤ S2 p x j := sum_nonneg (fun i _ => by positivity)
  have hlt : x j / (1 + x j) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  unfold alphaSq
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

lemma t_div_lt_one (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) {i : ℕ}
    (hi : i ∈ Icc 1 j) : t p i / (d p i + x j) < 1 := by
  have hx0 := (hs j hj).1
  have := t_bounds hp (Icc_sub hj hi)
  have := d_ge hp i
  rw [div_lt_one (by linarith)]; linarith


lemma x_lt_succ (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p)
    (hj1 : j + 1 ∈ Icc 1 p) : x j < x (j + 1) := by
  obtain ⟨hx0, hx⟩ := hs j hj
  obtain ⟨hy0, hy⟩ := hs (j+1) hj1
  by_contra hcon
  push Not at hcon
  rw [sum_Icc_succ_top (by omega)] at hy
  have hpos : 0 < t p (j+1) ^ 2 / (d p (j+1) + x (j+1)) := by
    have := t_sq_pos hp hj1
    have := d_ge hp (j+1)
    positivity
  have hle : ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + x j) ≤
      ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + x (j+1)) := by
    apply sum_le_sum
    intro i hi
    have := d_ge hp i
    have := t_sq_pos hp (Icc_sub hj hi)
    apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

lemma x_mono (hp : 2 ≤ p) (hs : Sec p x) {j k : ℕ} (hj : j ∈ Icc 1 p) (hk : k ∈ Icc 1 p)
    (hjk : j ≤ k) : x j ≤ x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_refl _
  | succ k hjk ih =>
    have hk' : k ∈ Icc 1 p := by rw [mem_Icc] at *; omega
    exact (ih hk').trans (x_lt_succ hp hs hk' hk).le

lemma x_one_lt (hp : 2 ≤ p) (hs : Sec p x) : x 1 < 1 / D p := by
  have h1 : (1:ℕ) ∈ Icc 1 p := by rw [mem_Icc]; omega
  obtain ⟨hx0, hx⟩ := hs 1 h1
  have hD := D_ge hp
  simp [t, d] at hx
  rw [hx, one_div, inv_lt_inv₀ (by linarith) (by linarith)]
  linarith

/-- ρ identity: q_j(z_1) = 1/((1+ρ(x_j))(D+x_j)²). -/
lemma one_add_rho_eq (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    1 + S2 p x j = 1 + rho p (x j) := by
  obtain ⟨hx0, hx⟩ := hs j hj
  have hD := D_ge hp
  have h1 : (1:ℕ) ∈ Icc 1 j := by rw [mem_Icc] at *; omega
  set T := ∑ i ∈ (Icc 1 j).erase 1, t p i ^ 2 with hT
  have hsec : x j = 1 / (D p + x j) + T / (1 + x j) := by
    rw [hT, sum_div]
    have : ∑ i ∈ (Icc 1 j).erase 1, t p i ^ 2 / (d p i + x j)
        = ∑ i ∈ (Icc 1 j).erase 1, t p i ^ 2 / (1 + x j) := by
      apply sum_congr rfl
      intro i hi
      have : i ≠ 1 := ne_of_mem_erase hi
      simp [d, this]
    rw [← this]
    conv_lhs => rw [hx, ← add_sum_erase _ _ h1]
    simp [t, d]
  have hS : S2 p x j = 1 / (D p + x j) ^ 2 + T / (1 + x j) ^ 2 := by
    unfold S2
    rw [← add_sum_erase _ _ h1]
    have : ∑ i ∈ (Icc 1 j).erase 1, t p i ^ 2 / (d p i + x j) ^ 2
        = ∑ i ∈ (Icc 1 j).erase 1, t p i ^ 2 / (1 + x j) ^ 2 := by
      apply sum_congr rfl
      intro i hi
      have : i ≠ 1 := ne_of_mem_erase hi
      simp [d, this]
    rw [this, ← sum_div]
    have ht1 : t p 1 = 1 := by simp [t]
    have hd1 : d p 1 = D p := by simp [d]
    rw [ht1, hd1, one_pow]
  have hxp : 0 < 1 + x j := by linarith
  have hDx : 0 < D p + x j := by linarith
  have hT2 : T / (1 + x j) ^ 2 = (x j - 1 / (D p + x j)) / (1 + x j) := by
    have : T / (1 + x j) = x j - 1 / (D p + x j) := by linarith
    rw [← this]; field_simp
  rw [hS, hT2]
  unfold rho
  field_simp
  ring

lemma q_one_eq (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    q p x j 1 = 1 / ((1 + rho p (x j)) * (D p + x j) ^ 2) := by
  have h1 : (1:ℕ) ∈ Icc 1 j := by rw [mem_Icc] at *; omega
  have hx0 := (hs j hj).1
  have hD := D_ge hp
  unfold q alphaSq
  rw [ite_eq_left h1, ← one_add_rho_eq hp hs hj]
  simp [t, d]
  have : 0 < 1 + S2 p x j := by
    have : 0 ≤ S2 p x j := sum_nonneg (fun i _ => by positivity)
    linarith
  field_simp

lemma rho_mono {a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) : rho p a ≤ rho p b := by
  have hD := D_ge hp
  unfold rho
  have h1 : a / (1 + a) ≤ b / (1 + b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : (1 - D p) / ((D p + a) ^ 2 * (1 + a)) ≤ (1 - D p) / ((D p + b) ^ 2 * (1 + b)) := by
    have e : ∀ y : ℝ, (1 - D p) / ((D p + y) ^ 2 * (1 + y)) = -((D p - 1) / ((D p + y) ^ 2 * (1 + y))) := by
      intro y; rw [← neg_div]; congr 1; ring
    rw [e, e, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    apply mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
  linarith

lemma rho_ge {y : ℝ} (hp : 2 ≤ p) (hy : 0 ≤ y) : (y - 1 / D p) / (1 + y) ≤ rho p y := by
  have hD := D_ge hp
  unfold rho
  have h : (1 - D p) / ((D p + y) ^ 2 * (1 + y)) ≥ -((1 / D p) / (1 + y)) := by
    have e : (1 - D p) / ((D p + y) ^ 2 * (1 + y)) = -((D p - 1) / ((D p + y) ^ 2 * (1 + y))) := by
      rw [← neg_div]; congr 1; ring
    rw [e, ge_iff_le, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : D p - 1 ≤ 1 / D p * (D p + y) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; nlinarith
    have h' : 0 < 1 + y := by linarith
    calc (D p - 1) * (1 + y) ≤ (1 / D p * (D p + y) ^ 2) * (1 + y) :=
          mul_le_mul_of_nonneg_right h3 h'.le
      _ = _ := by ring
    
  have e2 : (y - 1 / D p) / (1 + y) = y / (1 + y) - (1 / D p) / (1 + y) := by ring
  linarith

lemma one_add_rho_pos {y : ℝ} (hp : 2 ≤ p) (hy : 0 ≤ y) : 0 < 1 + rho p y := by
  have hD := D_ge hp
  have h := rho_ge hp hy
  have : -(1 / D p) ≤ (y - 1 / D p) / (1 + y) := by
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ y * (1 / D p) := by positivity
    nlinarith
  have : 1 / D p ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hD
  linarith


lemma q_one_val {j : ℕ} (hj : j ∈ Icc 1 p) : q p x j 1 = alphaSq p x j * (1 / (D p + x j) ^ 2) := by
  have h1 : (1:ℕ) ∈ Icc 1 j := by rw [mem_Icc] at *; omega
  unfold q
  rw [ite_eq_left h1]
  simp [t, d]

lemma q_nonneg (j i : ℕ) (hs : Sec p x) (hp : 2 ≤ p) (hj : j ∈ Icc 1 p) : 0 ≤ q p x j i := by
  have := (alphaSq_bounds hp hs hj).1
  unfold q; split_ifs
  · positivity
  · exact le_refl _

lemma q_le_one (j i : ℕ) (hs : Sec p x) (hp : 2 ≤ p) (hj : j ∈ Icc 1 p) : q p x j i ≤ 1 := by
  have h := (alphaSq_bounds hp hs hj)
  unfold q; split_ifs with hi
  · have h1 := t_div_lt_one hp hs hj hi
    have hx0 := (hs j hj).1
    have hd := d_ge hp i
    have ht := t_bounds hp (Icc_sub hj hi)
    have : t p i ^ 2 / (d p i + x j) ^ 2 ≤ 1 := by
      rw [← div_pow]; exact pow_le_one₀ (by have := ht.1; positivity) h1.le
    calc alphaSq p x j * (t p i ^ 2 / (d p i + x j) ^ 2) ≤ 1 * 1 :=
          mul_le_mul h.2 this (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · norm_num

lemma r_bounds (hp : 2 ≤ p) (hs : Sec p x) :
    1 / (8 * D p ^ 2) ≤ rr p x ∧ rr p x ≤ 1 / D p ^ 2 := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hD := D_ge hp
  have hx0 := (hs p hp1).1
  have hxs := x_le_sqrt hp hs hp1
  have hpp : (p:ℝ) ≤ D p := by unfold D; have : (0:ℝ) ≤ p := by positivity
                               linarith
  have hsq : Real.sqrt p ≤ D p := by
    apply Real.sqrt_le_iff.2; refine ⟨by linarith, ?_⟩
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have ha := alphaSq_bounds hp hs hp1
  unfold rr; rw [q_one_val hp1]
  constructor
  · have h4 : (D p + x p) ^ 2 ≤ 4 * D p ^ 2 := by nlinarith
    calc 1 / (8 * D p ^ 2) = (1/2) * (1 / (4 * D p ^ 2)) := by field_simp; ring
      _ ≤ alphaSq p x p * (1 / (D p + x p) ^ 2) := by
        apply mul_le_mul ha.1 _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) h4
  · calc alphaSq p x p * (1 / (D p + x p) ^ 2) ≤ 1 * (1 / D p ^ 2) := by
          apply mul_le_mul ha.2 _ (by positivity) (by norm_num)
          apply one_div_le_one_div_of_le (by positivity); nlinarith
      _ = 1 / D p ^ 2 := one_mul _

lemma q_one_antitone (hp : 2 ≤ p) (hs : Sec p x) {j k : ℕ} (hj : j ∈ Icc 1 p) (hk : k ∈ Icc 1 p)
    (hjk : j ≤ k) : q p x k 1 ≤ q p x j 1 := by
  rw [q_one_eq hp hs hj, q_one_eq hp hs hk]
  have hD := D_ge hp
  have hxm := x_mono hp hs hj hk hjk
  have hx0 := (hs j hj).1
  have hr := rho_mono (p := p) hp hx0.le hxm
  have hpj := one_add_rho_pos hp hx0.le
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)

lemma rr_le_q_one (hp : 2 ≤ p) (hs : Sec p x) {j : ℕ} (hj : j ∈ Icc 1 p) :
    rr p x ≤ q p x j 1 := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  exact q_one_antitone hp hs hj hp1 (by simpa using (mem_Icc.1 hj).2)

lemma q_one_first (hp : 2 ≤ p) (hs : Sec p x) : 63 / (64 * D p ^ 2) ≤ q p x 1 1 := by
  have h1 : (1:ℕ) ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hD := D_ge hp
  have hx0 := (hs 1 h1).1
  have hx1 := x_one_lt hp hs
  rw [q_one_val h1]
  unfold alphaSq S2
  have : Icc 1 1 = ({1} : Finset ℕ) := rfl
  rw [this, sum_singleton]
  have ht1 : t p 1 = 1 := by simp [t]
  have hd1 : d p 1 = D p := by simp [d]
  rw [ht1, hd1]
  have hpos : 0 < D p + x 1 := by linarith
  have hlt : (D p + x 1) ^ 2 ≤ D p ^ 2 + 3 := by
    have : x 1 * D p < 1 := by
      have := mul_lt_mul_of_pos_right hx1 (show 0 < D p by linarith)
      rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
    have : x 1 < 1 := by
      have : 1 / D p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    nlinarith
  have e : 1 / (1 + 1 ^ 2 / (D p + x 1) ^ 2) * (1 / (D p + x 1) ^ 2) = 1 / ((D p + x 1) ^ 2 + 1) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


lemma x_last_gt (hp : 2 ≤ p) (hs : Sec p x) : 1 / 5 < x p := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have h2 : (2:ℕ) ∈ Icc 1 p := by rw [mem_Icc]; omega
  obtain ⟨hx0, hx⟩ := hs p hp1
  have hsum : t p 2 ^ 2 / (d p 2 + x p) ≤ ∑ i ∈ Icc 1 p, t p i ^ 2 / (d p i + x p) := by
    apply single_le_sum (f := fun i => t p i ^ 2 / (d p i + x p)) _ h2
    intro i hi
    have := d_ge hp i
    positivity
  rw [← hx] at hsum
  have hd2 : d p 2 = 1 := by simp [d]
  have ht2 := (t_bounds hp h2).1
  rw [hd2, div_le_iff₀ (by linarith)] at hsum
  by_contra hcon
  push Not at hcon
  nlinarith

lemma rho_last (hp : 2 ≤ p) (hs : Sec p x) : 11 / 96 ≤ rho p (x p) := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hx0 := (hs p hp1).1
  have hg := x_last_gt hp hs
  have hD := D_ge hp
  have h1 : 1 / D p ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hD
  refine le_trans ?_ (rho_ge hp hx0.le)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma alphaSq_last (hp : 2 ≤ p) (hs : Sec p x) : alphaSq p x p ≤ 96 / 107 := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have h := rho_last hp hs
  have e := one_add_rho_eq hp hs hp1
  unfold alphaSq
  rw [e, div_le_div_iff₀ (by linarith [one_add_rho_pos hp (hs p hp1).1.le]) (by norm_num)]
  linarith

lemma rr_le (hp : 2 ≤ p) (hs : Sec p x) : rr p x ≤ 9 / (10 * D p ^ 2) := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hD := D_ge hp
  have hx0 := (hs p hp1).1
  unfold rr; rw [q_one_val hp1]
  have h := alphaSq_last hp hs
  have h0 := (alphaSq_bounds hp hs hp1).1
  have : 1 / (D p + x p) ^ 2 ≤ 1 / D p ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  calc alphaSq p x p * (1 / (D p + x p) ^ 2) ≤ (96 / 107) * (1 / D p ^ 2) :=
        mul_le_mul h this (by positivity) (by norm_num)
    _ ≤ 9 / (10 * D p ^ 2) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (D p)]

lemma D_sq (p : ℕ) : D p ^ 2 = 64 * (p:ℝ) ^ 2 := by unfold D; ring

lemma q_first_gap (hp : 2 ≤ p) (hs : Sec p x) : 1 / (20 * D p ^ 2) ≤ q p x 1 1 - rr p x := by
  have h1 := q_one_first hp hs
  have h2 := rr_le hp hs
  have hD := D_ge hp
  have hpos : 0 < D p ^ 2 := by positivity
  have : 63 / (64 * D p ^ 2) - 9 / (10 * D p ^ 2) = (54 / 640) * (1 / D p ^ 2) := by
    field_simp; ring
  have h3 : 1 / (20 * D p ^ 2) = (1 / 20) * (1 / D p ^ 2) := by field_simp
  have : 0 < 1 / D p ^ 2 := by positivity
  linarith

/-- mean hit probability of the first leaf: Σ_j q_j(z_1) ≥ p (r + η). -/
lemma sum_q_leaf1 (hp : 2 ≤ p) (hs : Sec p x) :
    (p:ℝ) * (rr p x + eta p) ≤ ∑ j ∈ Icc 1 p, q p x j 1 := by
  have h1 : (1:ℕ) ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hD := D_ge hp
  have hp0 : (0:ℝ) < p := by positivity
  rw [← add_sum_erase _ _ h1]
  have hrest : ∑ j ∈ (Icc 1 p).erase 1, rr p x ≤ ∑ j ∈ (Icc 1 p).erase 1, q p x j 1 :=
    sum_le_sum (fun j hj => rr_le_q_one hp hs (mem_of_mem_erase hj))
  have hcard : ((Icc 1 p).erase 1).card = p - 1 := by
    rw [card_erase_of_mem h1]; simp
  rw [sum_const, hcard, nsmul_eq_mul] at hrest
  have hgap := q_first_gap hp hs
  have hpm : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hpm] at hrest
  have : (p:ℝ) * eta p = 1 / (20 * D p ^ 2) := by
    unfold eta; field_simp
  nlinarith

lemma q_diag_ge (hp : 2 ≤ p) (hs : Sec p x) {i : ℕ} (hi : i ∈ Icc 2 p) :
    1 / (32 * (p:ℝ)) ≤ q p x i i := by
  have hip : i ∈ Icc 1 p := by rw [mem_Icc] at *; omega
  have hi1 : i ≠ 1 := by rw [mem_Icc] at hi; omega
  have hii : i ∈ Icc 1 i := by rw [mem_Icc] at *; omega
  have hx0 := (hs i hip).1
  have hxs := x_le_sqrt hp hs hip
  have hsp : Real.sqrt i ≤ Real.sqrt p := by
    apply Real.sqrt_le_sqrt; exact_mod_cast (mem_Icc.1 hi).2
  have ha := (alphaSq_bounds hp hs hip).1
  have ht := (t_bounds hp hip).1
  have hp0 : (0:ℝ) < p := by positivity
  have hs1 : (1:ℝ) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have h4 : (1 + x i) ^ 2 ≤ 4 * p := by
    have : x i ≤ Real.sqrt p := hxs
    nlinarith
  unfold q
  rw [ite_eq_left hii]
  have hd : d p i = 1 := by simp [d, hi1]
  rw [hd]
  have ht2 : 1 / 4 ≤ t p i ^ 2 := by nlinarith
  have h16 : 1 / (16 * (p:ℝ)) ≤ t p i ^ 2 / (1 + x i) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 / (32 * (p:ℝ)) = (1/2) * (1 / (16 * (p:ℝ))) := by field_simp; ring
    _ ≤ _ := mul_le_mul ha h16 (by positivity) (by linarith)


lemma p_mul_small (hp : 2 ≤ p) (hs : Sec p x) :
    (p:ℝ) * (rr p x + eta p) ≤ 1 / (32 * (p:ℝ)) := by
  have hr := (r_bounds hp hs).2
  have hp0 : (0:ℝ) < p := by positivity
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hDs := D_sq p
  have e1 : (p:ℝ) * (1 / D p ^ 2 + eta p) = 1 / (64 * p) + 1 / (1280 * p ^ 2) := by
    unfold eta; rw [hDs]; field_simp; ring
  have e2 : 1 / (64 * (p:ℝ)) + 1 / (1280 * p ^ 2) ≤ 1 / (32 * p) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hp0 hp0, mul_pos (mul_pos hp0 hp0) hp0]
  have : (p:ℝ) * (rr p x + eta p) ≤ (p:ℝ) * (1 / D p ^ 2 + eta p) := by
    apply mul_le_mul_of_nonneg_left _ hp0.le; linarith
  linarith

lemma sum_q_all (hp : 2 ≤ p) (hs : Sec p x) {i : ℕ} (hi : i ∈ Icc 1 p) :
    (p:ℝ) * (rr p x + eta p) ≤ ∑ j ∈ Icc 1 p, q p x j i := by
  by_cases h1 : i = 1
  · subst h1; exact sum_q_leaf1 hp hs
  · have hi2 : i ∈ Icc 2 p := by rw [mem_Icc] at *; omega
    have hdiag := q_diag_ge hp hs hi2
    have hle : q p x i i ≤ ∑ j ∈ Icc 1 p, q p x j i :=
      single_le_sum (f := fun j => q p x j i) (fun j hj => q_nonneg j i hs hp hj) hi
    linarith [p_mul_small hp hs]

/-- generic pooled-miss bound from `1 - u ≤ e^{-u}`. -/
lemma pooled_le_exp {ι : Type*} (s : Finset ι) (J : Finset ℕ) (μ : ι → ℝ) (Q : ℕ → ι → ℝ)
    (N : ℕ) (c : ℝ) (hμ0 : ∀ i ∈ s, 0 ≤ μ i) (hμ1 : ∑ i ∈ s, μ i ≤ 1)
    (_hQ0 : ∀ j ∈ J, ∀ i ∈ s, 0 ≤ Q j i) (hQ1 : ∀ j ∈ J, ∀ i ∈ s, Q j i ≤ 1)
    (hc : ∀ i ∈ s, c ≤ ∑ j ∈ J, Q j i) (_hN : 0 ≤ (N:ℝ)) :
    ∑ i ∈ s, μ i * ∏ j ∈ J, (1 - Q j i) ^ N ≤ Real.exp (-(N * c)) := by
  have hterm : ∀ i ∈ s, ∏ j ∈ J, (1 - Q j i) ^ N ≤ Real.exp (-(N * c)) := by
    intro i hi
    calc ∏ j ∈ J, (1 - Q j i) ^ N ≤ ∏ j ∈ J, Real.exp (-(N * Q j i)) := by
          refine Finset.prod_le_prod₀ (fun j hj => pow_nonneg (by linarith [hQ1 j hj i hi]) _) (fun j hj => ?_)
          have := Real.one_sub_le_exp_neg (Q j i)
          calc (1 - Q j i) ^ N ≤ (Real.exp (-Q j i)) ^ N :=
                pow_le_pow_left₀ (by linarith [hQ1 j hj i hi]) this N
            _ = Real.exp (-(N * Q j i)) := by
                rw [← Real.exp_natCast_mul]; congr 1; ring
      _ = Real.exp (∑ j ∈ J, -(N * Q j i)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(N * c)) := by
          apply Real.exp_le_exp.2
          rw [sum_neg_distrib, ← mul_sum]
          have := hc i hi
          nlinarith
  calc ∑ i ∈ s, μ i * ∏ j ∈ J, (1 - Q j i) ^ N ≤ ∑ i ∈ s, μ i * Real.exp (-(N * c)) :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hterm i hi) (hμ0 i hi))
    _ = (∑ i ∈ s, μ i) * Real.exp (-(N * c)) := by rw [sum_mul]
    _ ≤ 1 * Real.exp (-(N * c)) := mul_le_mul_of_nonneg_right hμ1 (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `M_pool = Σ_i μ_{z_i} Π_j (1 - q_j(z_i))^N`, with `μ_{z_i} = q_p(z_i)` (ψ_p = g). -/
def Mpool (p : ℕ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 p, q p x p i * ∏ j ∈ Icc 1 p, (1 - q p x j i) ^ N

/-- `M_j^single = Σ_i μ_{z_i} (1 - q_j(z_i))^{N_tot}`. -/
def Msingle (p : ℕ) (x : ℕ → ℝ) (Ntot : ℕ) (j : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 p, q p x p i * (1 - q p x j i) ^ Ntot

lemma sum_mu_le_one (hp : 2 ≤ p) (_hs : Sec p x) : ∑ i ∈ Icc 1 p, q p x p i ≤ 1 := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hS0 : 0 ≤ S2 p x p := sum_nonneg (fun i _ => by positivity)
  have : ∑ i ∈ Icc 1 p, q p x p i = alphaSq p x p * S2 p x p := by
    unfold q S2
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi; rw [ite_eq_left hi]
  rw [this]
  unfold alphaSq
  rw [one_div, inv_mul_eq_div, div_le_one (by linarith)]
  linarith

lemma Mpool_le (hp : 2 ≤ p) (hs : Sec p x) (N : ℕ) :
    Mpool p x N ≤ Real.exp (-((p * N : ℕ) * (rr p x + eta p))) := by
  have := pooled_le_exp (Icc 1 p) (Icc 1 p) (fun i => q p x p i) (fun j i => q p x j i) N
    ((p:ℝ) * (rr p x + eta p)) (fun i _ => q_nonneg p i hs hp (by rw [mem_Icc]; omega))
    (sum_mu_le_one hp hs) (fun j hj i _ => q_nonneg j i hs hp hj)
    (fun j hj i _ => q_le_one j i hs hp hj) (fun i hi => sum_q_all hp hs hi) (by positivity)
  unfold Mpool
  convert this using 2
  push_cast; ring

lemma Mpool_nonneg (hp : 2 ≤ p) (hs : Sec p x) (N : ℕ) : 0 ≤ Mpool p x N := by
  unfold Mpool
  apply sum_nonneg; intro i hi
  apply mul_nonneg (q_nonneg p i hs hp (by rw [mem_Icc]; omega))
  apply prod_nonneg; intro j hj
  exact pow_nonneg (by linarith [q_le_one j i hs hp hj]) _

lemma Msingle_ge (hp : 2 ≤ p) (hs : Sec p x) (Ntot : ℕ) {j : ℕ} (hj : j ∈ Icc 1 p) :
    rr p x * (1 - rr p x) ^ Ntot ≤ Msingle p x Ntot j := by
  have hp1 : p ∈ Icc 1 p := by rw [mem_Icc]; omega
  have h1 : (1:ℕ) ∈ Icc 1 p := by rw [mem_Icc]; omega
  have hnn : ∀ i ∈ Icc 1 p, 0 ≤ q p x p i * (1 - q p x j i) ^ Ntot := by
    intro i hi
    exact mul_nonneg (q_nonneg p i hs hp hp1)
      (pow_nonneg (by linarith [q_le_one j i hs hp hj]) _)
  have hr := r_bounds hp hs
  have hD := D_ge hp
  have hrpos : 0 < rr p x := lt_of_lt_of_le (by positivity) hr.1
  by_cases hjp : j = p
  · rw [hjp] at hnn
    have := single_le_sum (f := fun i => q p x p i * (1 - q p x p i) ^ Ntot) hnn h1
    rw [hjp]
    simpa [Msingle, rr] using this
  · have hjp' : j < p := lt_of_le_of_ne (mem_Icc.1 hj).2 hjp
    have hp2 : p ∈ Icc 2 p := by rw [mem_Icc]; omega
    have := single_le_sum (f := fun i => q p x p i * (1 - q p x j i) ^ Ntot) hnn hp1
    have hq0 : q p x j p = 0 := by
      unfold q; rw [ite_eq_right]; rw [mem_Icc]; omega
    simp only [hq0, sub_zero, one_pow, mul_one] at this
    have hd := q_diag_ge hp hs hp2
    have hp0 : (0:ℝ) < p := by positivity
    have h3 : rr p x ≤ 1 / (32 * (p:ℝ)) := by
      refine hr.2.trans ?_
      rw [D_sq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2:ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hD1 : 1 / D p ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h4 : (1 - rr p x) ^ Ntot ≤ 1 :=
      pow_le_one₀ (by linarith [hr.2]) (by linarith)
    calc rr p x * (1 - rr p x) ^ Ntot ≤ rr p x * 1 := mul_le_mul_of_nonneg_left h4 hrpos.le
      _ ≤ q p x p p := by linarith
      _ ≤ _ := by unfold Msingle; exact this

lemma exp_neg_le_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    Real.exp (-(r + r ^ 2)) ≤ 1 - r := by
  have hu : 0 ≤ r + r ^ 2 := by positivity
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h2 : 1 - r ≥ 0 := by linarith
  have : (1 - r) * (1 + (r + r ^ 2) + (r + r ^ 2) ^ 2 / 2 + (r + r ^ 2) ^ 3 / 6) ≤
      (1 - r) * Real.exp (r + r ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h2
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg h0 (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]


lemma eta_val (p : ℕ) (hp : 0 < p) : eta p = 1 / (1280 * (p:ℝ) ^ 3) := by
  have : (0:ℝ) < p := by exact_mod_cast hp
  unfold eta; rw [D_sq]; field_simp; ring

lemma rr_sq_le (hp : 2 ≤ p) (hs : Sec p x) : rr p x ^ 2 ≤ eta p / 2 := by
  have hr := r_bounds hp hs
  have hp0 : (0:ℝ) < p := by positivity
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hr0 : 0 ≤ rr p x := le_trans (by positivity) hr.1
  have h1 : rr p x ^ 2 ≤ (1 / (64 * (p:ℝ) ^ 2)) ^ 2 := by
    have := hr.2; rw [D_sq] at this
    exact pow_le_pow_left₀ hr0 this 2
  refine h1.trans ?_
  rw [eta_val p (by omega), div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hp0 3, pow_pos hp0 4, mul_pos (pow_pos hp0 3) (show (0:ℝ) < p - 1 by linarith)]

/-- **Proposition 1 (real-analysis core).** -/
theorem star_pooling_advantage (hp : 2 ≤ p) (hs : Sec p x) (N : ℕ)
    (hN : 2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) ≤ N)
    (W Δ : ℝ) (_hW0 : 0 ≤ W) (hW : W ≤ 8 * (p:ℝ) ^ 3) (hΔ : 1 ≤ Δ)
    {j : ℕ} (hj : j ∈ Icc 1 p) :
    0 < Msingle p x (p * N) j ∧
      W * Mpool p x N / (Δ * Msingle p x (p * N) j) ≤ 1 / 2 := by
  have hp0 : (0:ℝ) < p := by positivity
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  set r := rr p x with hrdef
  have hr := r_bounds hp hs
  have hD := D_ge hp
  have hDs := D_sq p
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have hrD : r ≤ 1 / (64 * (p:ℝ) ^ 2) := by have := hr.2; rwa [hDs] at this
  have hrhalf : r ≤ 1 / 2 := by
    refine hrD.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set E : ℝ := ((p * N : ℕ) : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  -- single-depth lower bound
  have hMs : r * Real.exp (-(E * (r + r ^ 2))) ≤ Msingle p x (p * N) j := by
    refine le_trans ?_ (Msingle_ge hp hs (p * N) hj)
    apply mul_le_mul_of_nonneg_left _ hr0.le
    calc Real.exp (-(E * (r + r ^ 2))) = (Real.exp (-(r + r ^ 2))) ^ (p * N) := by
          rw [← Real.exp_natCast_mul]; congr 1; rw [hE]; ring
      _ ≤ (1 - r) ^ (p * N) :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_one_sub hr0.le hrhalf) _
  have hMspos : 0 < Msingle p x (p * N) j :=
    lt_of_lt_of_le (by positivity) hMs
  refine ⟨hMspos, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hMp := Mpool_le hp hs N
  have hMp0 := Mpool_nonneg hp hs N
  -- key inequality
  have hsq := rr_sq_le hp hs
  have hηpos : 0 < eta p := by rw [eta_val p (by omega)]; positivity
  have hlog : Real.log (8192 * (p:ℝ) ^ 5) ≤ E * (eta p - r ^ 2) := by
    have h3 : E * (eta p / 2) ≤ E * (eta p - r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0
    refine le_trans ?_ h3
    rw [eta_val p (by omega), hE]
    push_cast
    have : (p:ℝ) * N * (1 / (1280 * (p:ℝ) ^ 3) / 2) = N / (2560 * p ^ 2) := by
      field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hkey : Real.exp (-(E * (eta p - r ^ 2))) ≤ r / (16 * (p:ℝ) ^ 3) := by
    calc Real.exp (-(E * (eta p - r ^ 2))) ≤ Real.exp (-Real.log (8192 * (p:ℝ) ^ 5)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / (8192 * (p:ℝ) ^ 5) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ r / (16 * (p:ℝ) ^ 3) := by
          have h1 : 1 / (64 * (p:ℝ) ^ 2) ≥ r := hrD
          have h8 := hr.1
          rw [hDs] at h8
          refine le_trans ?_ (div_le_div_of_nonneg_right h8 (by positivity))
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hp0 5]
  have hsplit : Real.exp (-(E * (r + eta p))) =
      Real.exp (-(E * (r + r ^ 2))) * Real.exp (-(E * (eta p - r ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp0 := Real.exp_pos (-(E * (r + r ^ 2)))
  have hMp' : Mpool p x N ≤ Real.exp (-(E * (r + eta p))) := by
    have := hMp; rwa [hE]
  calc W * Mpool p x N ≤ 8 * (p:ℝ) ^ 3 * Mpool p x N := mul_le_mul_of_nonneg_right hW hMp0
    _ ≤ 8 * (p:ℝ) ^ 3 * Real.exp (-(E * (r + eta p))) :=
        mul_le_mul_of_nonneg_left hMp' (by positivity)
    _ = 8 * (p:ℝ) ^ 3 * (Real.exp (-(E * (r + r ^ 2))) * Real.exp (-(E * (eta p - r ^ 2)))) := by
        rw [hsplit]
    _ ≤ 8 * (p:ℝ) ^ 3 * (Real.exp (-(E * (r + r ^ 2))) * (r / (16 * (p:ℝ) ^ 3))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hkey hexp0.le
    _ = (1 / 2) * (r * Real.exp (-(E * (r + r ^ 2)))) := by
        field_simp; ring
    _ ≤ (1 / 2) * Msingle p x (p * N) j := by linarith
    _ ≤ 1 / 2 * (Δ * Msingle p x (p * N) j) := by nlinarith


/-- Non-vacuity: positive roots of the secular equation exist. -/
lemma secular_root_exists (hp : 2 ≤ p) {j : ℕ} (hj : j ∈ Icc 1 p) :
    ∃ y : ℝ, 0 < y ∧ y = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + y) := by
  have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
  let f : ℝ → ℝ := fun y => y - ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + y)
  have hcont : ContinuousOn f (Set.Icc 0 (j:ℝ)) := by
    apply ContinuousOn.sub continuousOn_id
    refine continuousOn_finsetSum (f := fun i y => t p i ^ 2 / (d p i + y)) (Icc 1 j) ?_
    intro i hi
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro y hy
    show d p i + y ≠ 0
    have := d_ge hp i
    have := hy.1
    linarith
  have hf0 : f 0 < 0 := by
    show (0:ℝ) - ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + 0) < 0
    have : 0 < ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + 0) := by
      apply sum_pos
      · intro i hi
        have := d_ge hp i
        have := t_sq_pos hp (Icc_sub hj hi)
        positivity
      · exact ⟨1, by rw [mem_Icc]; omega⟩
    linarith
  have hfj : 0 ≤ f j := by
    show (j:ℝ) - ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + j) ≥ 0
    have hj0 : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have : ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + j) ≤ ∑ i ∈ Icc 1 j, (1:ℝ) := by
      apply sum_le_sum; intro i hi
      have := d_ge hp i
      have := t_sq_le hp (Icc_sub hj hi)
      calc t p i ^ 2 / (d p i + j) ≤ 1 / (d p i + j) :=
            div_le_div_of_nonneg_right ‹t p i ^ 2 ≤ 1› (by linarith)
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simp at this
    have hj2 : (j:ℝ) ≥ ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + j) := by simpa using this
    linarith
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ j) hcont
    (show (0:ℝ) ∈ Set.Icc (f 0) (f j) from ⟨hf0.le, hfj⟩)
  refine ⟨y, ?_, ?_⟩
  · rcases hy.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hfy; linarith
  · have : y - ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + y) = 0 := hfy
    linarith

/-- Uniqueness of the positive root. -/
lemma secular_root_unique (hp : 2 ≤ p) {j : ℕ} (hj : j ∈ Icc 1 p) {y y' : ℝ} (hy : 0 < y)
    (hy' : 0 < y') (e : y = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + y))
    (e' : y' = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + y')) : y = y' := by
  have key : ∀ a b : ℝ, 0 < a → a < b → b = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + b) →
      a = ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + a) → False := by
    intro a b ha hab eb ea
    have : ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + b) < ∑ i ∈ Icc 1 j, t p i ^ 2 / (d p i + a) := by
      apply sum_lt_sum_of_nonempty ⟨1, by rw [mem_Icc]; have := (mem_Icc.1 hj).1; omega⟩
      intro i hi
      have := d_ge hp i
      have := t_sq_pos hp (Icc_sub hj hi)
      apply div_lt_div_of_pos_left ‹0 < t p i ^ 2› (by linarith) (by linarith)
    linarith
  rcases lt_trichotomy y y' with h | h | h
  · exact (key y y' hy h e' e).elim
  · exact h
  · exact (key y' y hy' h e e').elim

lemma sec_exists (hp : 2 ≤ p) : ∃ x : ℕ → ℝ, Sec p x := by
  classical
  refine ⟨fun j => if h : j ∈ Icc 1 p then (secular_root_exists hp h).choose else 0, ?_⟩
  intro j hj
  simp only [dite_eq_left hj]
  exact (secular_root_exists hp hj).choose_spec

/-- The same, stated for the minimum over depths. -/
theorem star_pooling_advantage_min (hp : 2 ≤ p) (hs : Sec p x) (N : ℕ)
    (hN : 2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) ≤ N)
    (W Δ : ℝ) (hW0 : 0 ≤ W) (hW : W ≤ 8 * (p:ℝ) ^ 3) (hΔ : 1 ≤ Δ) :
    0 < (Icc 1 p).inf' ⟨1, by rw [mem_Icc]; omega⟩ (Msingle p x (p * N)) ∧
    W * Mpool p x N / (Δ * (Icc 1 p).inf' ⟨1, by rw [mem_Icc]; omega⟩ (Msingle p x (p * N)))
      ≤ 1 / 2 := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' (⟨1, by rw [mem_Icc]; omega⟩ :
    (Icc 1 p).Nonempty) (Msingle p x (p * N))
  rw [hjeq]
  exact star_pooling_advantage hp hs N hN W Δ hW0 hW hΔ hj

/-- Shot budget: `N_tot = p ⌈2560 p² log(8192 p⁵)⌉ ≤ 46081 n³ log n`, `n = p + 1` (upper bound). -/
theorem star_shot_budget_bigO (hp : 2 ≤ p) :
    ((p * ⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊ : ℕ) : ℝ) ≤
      46081 * ((p:ℝ) + 1) ^ 3 * Real.log ((p:ℝ) + 1) := by
  have hp0 : (0:ℝ) < p := by positivity
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hl2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) h2
  have hl2' : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : Real.log (8192 * (p:ℝ) ^ 5) ≤ 18 * Real.log p := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 8192 = 13 * Real.log 2 := by
      rw [show (8192:ℝ) = 2 ^ 13 by norm_num, Real.log_pow]; norm_num
    rw [this]; push_cast; linarith
  have hlogp : 0 < Real.log p := by linarith
  have hL0 : 0 ≤ Real.log (8192 * (p:ℝ) ^ 5) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ (p:ℝ) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  have hc : (⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊ : ℝ) ≤
      2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  have h3 : (p:ℝ) * (2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) + 1) ≤
      46081 * (p:ℝ) ^ 3 * Real.log p := by
    have : (p:ℝ) * (2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)) ≤
        (p:ℝ) * (2560 * (p:ℝ) ^ 2 * (18 * Real.log p)) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      apply mul_le_mul_of_nonneg_left hL (by positivity)
    have h4 : (p:ℝ) ≤ (p:ℝ) ^ 3 * Real.log p := by
      have : (1:ℝ) ≤ (p:ℝ) ^ 2 * Real.log p := by nlinarith
      nlinarith
    nlinarith
  have h5 : (p:ℝ) ^ 3 * Real.log p ≤ ((p:ℝ) + 1) ^ 3 * Real.log ((p:ℝ) + 1) := by
    apply mul_le_mul (pow_le_pow_left₀ hp0.le (by linarith) 3)
      (Real.log_le_log hp0 (by linarith)) hlogp.le (by positivity)
  calc (p:ℝ) * (⌈2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5)⌉₊ : ℝ)
      ≤ (p:ℝ) * (2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) + 1) :=
        mul_le_mul_of_nonneg_left hc hp0.le
    _ ≤ 46081 * (p:ℝ) ^ 3 * Real.log p := h3
    _ ≤ 46081 * ((p:ℝ) + 1) ^ 3 * Real.log ((p:ℝ) + 1) := by nlinarith

end
end StarPooling
end ASQCI
