import Mathlib
import ASQCI.Core.Setting
import ASQCI.H2.PairBlock
import ASQCI.H2.Allocation
import ASQCI.H2.Perturbation
import ASQCI.H2.PoolingThreshold

/-!
# H2 chain: group bounds `U`, `L_j` from the product sampling model (Appendix C.2)

Discharges the hypotheses (i) of `pooling_threshold`: `omitW fp g⁰ ≤ U(ε)` and `L(ε) ≤ omitW (fs j) g⁰`,
from the explicit product form of the circuit sampling probabilities.  Binomial grouping of the product
weights `μ(x) = q^{|x|}(1-q)^{m-|x|}` (`sum_mu_cnt`), exclusion of the all-bonding configuration `S_0`,
`circProb_le : hit prob ≤ P⁺_{jr}`, `U_bound`, `L0_bound`, `Lj_bound`, bridge `omitW_eq_sum`,
and the assembled `pooling_threshold_model`.
The ADAPT trajectory and selection radius enter as hypotheses (circuit structure and `p j r ∈ [q_-,q_+]`);
they are treated in `Trajectory` and `SelectionPert`.
-/

open Finset ASQCI.H2Alloc ASQCI.H2Pert ASQCI.H2Adv ASQCI.H2Pair

namespace ASQCI
namespace H2Group

noncomputable def mu (q : ℝ) {m : ℕ} (x : Fin m → Bool) : ℝ := ∏ r, if x r then q else 1 - q

def cnt {m : ℕ} (j : ℕ) (x : Fin m → Bool) : ℕ := ∑ r : Fin m, if r.val < j ∧ x r = true then 1 else 0

lemma sum_cons {n : ℕ} (G : (Fin (n+1) → Bool) → ℝ) :
    ∑ x, G x = ∑ x' : Fin n → Bool, (G (Fin.cons false x') + G (Fin.cons true x')) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  rfl

lemma mu_cons (q : ℝ) {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    mu q (Fin.cons b x : Fin (n+1) → Bool) = (if b then q else 1 - q) * mu q x := by
  unfold mu; rw [Fin.prod_univ_succ]; simp [Fin.cons_succ]

lemma mu_cons_add (q : ℝ) {n : ℕ} (x : Fin n → Bool) :
    mu q (Fin.cons false x : Fin (n+1) → Bool) + mu q (Fin.cons true x : Fin (n+1) → Bool) = mu q x := by
  rw [mu_cons, mu_cons]; simp; ring

lemma sum_mu (q : ℝ) : ∀ m : ℕ, ∑ x : Fin m → Bool, mu q x = 1
  | 0 => by simp [mu]
  | m+1 => by
    rw [sum_cons]
    simp_rw [mu_cons_add]
    exact sum_mu q m

lemma cnt_cons_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    cnt 0 (Fin.cons b x : Fin (n+1) → Bool) = 0 := by
  simp [cnt]

lemma cnt_cons_succ {n : ℕ} (j : ℕ) (b : Bool) (x : Fin n → Bool) :
    cnt (j+1) (Fin.cons b x : Fin (n+1) → Bool) = (if b then 1 else 0) + cnt j x := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_succ]


/-- binomial recursion for the weighted sum, in terms of `R j F = Σ_r C(j,r) q^r (1-q)^(j-r) F r`. -/
noncomputable def R (q : ℝ) (j : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (j+1), (j.choose r : ℝ) * q ^ r * (1 - q) ^ (j - r) * F r

lemma R_succ (q : ℝ) (j : ℕ) (F : ℕ → ℝ) :
    R q (j+1) F = (1 - q) * R q j F + q * R q j (fun r => F (1 + r)) := by
  unfold R
  rw [Finset.sum_range_succ' _ (j+1)]
  have h1 : ∀ r ∈ range (j+1), ((j+1).choose (r+1) : ℝ) * q ^ (r+1) * (1-q) ^ (j+1-(r+1)) * F (r+1)
      = (j.choose r : ℝ) * q ^ (r+1) * (1-q)^(j-r) * F (r+1) +
        (j.choose (r+1) : ℝ) * q ^ (r+1) * (1-q)^(j-r) * F (r+1) := by
    intro r hr
    have : j + 1 - (r+1) = j - r := by omega
    rw [this, Nat.choose_succ_succ]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ r ∈ range (j+1), (j.choose r : ℝ) * q ^ (r+1) * (1-q)^(j-r) * F (r+1)
      = q * ∑ r ∈ range (j+1), (j.choose r : ℝ) * q ^ r * (1-q)^(j-r) * F (1 + r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_comm 1 r]; ring
  rw [h2]
  have h3 : (1 - q) * ∑ r ∈ range (j+1), (j.choose r : ℝ) * q ^ r * (1-q)^(j-r) * F r
      = (1-q)^(j+1) * F 0 + ∑ r ∈ range (j+1), (j.choose (r+1) : ℝ) * q ^ (r+1) * (1-q)^(j-r) * F (r+1) := by
    rw [Finset.sum_range_succ' _ j, Finset.sum_range_succ _ j]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_mul]
    rw [mul_add, Finset.mul_sum]
    have : ∀ r ∈ range j, (1 - q) * ((j.choose (r+1) : ℝ) * q ^ (r+1) * (1-q)^(j-(r+1)) * F (r+1))
        = (j.choose (r+1) : ℝ) * q ^ (r+1) * (1-q)^(j-r) * F (r+1) := by
      intro r hr
      have : j - r = (j - (r+1)) + 1 := by have := Finset.mem_range.mp hr; omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Nat.sub_zero]; ring
  rw [h3]; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; ring

lemma sum_mu_cnt (q : ℝ) : ∀ (j m : ℕ), j ≤ m → ∀ F : ℕ → ℝ,
    ∑ x : Fin m → Bool, mu q x * F (cnt j x) = R q j F
  | 0, m, _, F => by
    have : ∀ x : Fin m → Bool, cnt 0 x = 0 := fun x => by simp [cnt]
    simp_rw [this, ← Finset.sum_mul, sum_mu]; simp [R]
  | j+1, 0, h, F => by omega
  | j+1, m+1, h, F => by
    rw [sum_cons]
    have key : ∀ x' : Fin m → Bool,
        mu q (Fin.cons false x' : Fin (m+1) → Bool) * F (cnt (j+1) (Fin.cons false x' : Fin (m+1) → Bool)) +
        mu q (Fin.cons true x' : Fin (m+1) → Bool) * F (cnt (j+1) (Fin.cons true x' : Fin (m+1) → Bool))
        = (1 - q) * (mu q x' * F (cnt j x')) + q * (mu q x' * F (1 + cnt j x')) := by
      intro x'
      rw [mu_cons, mu_cons, cnt_cons_succ, cnt_cons_succ]; simp; ring_nf
    simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_mu_cnt q j m (by omega) F, sum_mu_cnt q j m (by omega) (fun r => F (1 + r)), R_succ]


lemma mu_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {m : ℕ} (x : Fin m → Bool) : 0 ≤ mu q x := by
  unfold mu; exact Finset.prod_nonneg fun r _ => by split_ifs <;> linarith

lemma mu_zero (q : ℝ) (m : ℕ) : mu q (fun _ : Fin m => false) = (1 - q) ^ m := by simp [mu]

lemma cnt_zero (j m : ℕ) : cnt j (fun _ : Fin m => false) = 0 := by simp [cnt]

/-- Excluding the all-bonding configuration, upper bound by a function of the group count. -/
lemma sum_excl_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {j m : ℕ} (hj : j ≤ m) (F : ℕ → ℝ)
    (h : (Fin m → Bool) → ℝ)
    (hh : ∀ x, x ≠ (fun _ => false) → h x ≤ F (cnt j x)) :
    ∑ x, mu q x * (if x = (fun _ => false) then 0 else h x) ≤ R q j F - (1 - q) ^ m * F 0 := by
  have : R q j F - (1 - q) ^ m * F 0 =
      ∑ x : Fin m → Bool, (mu q x * F (cnt j x) - if x = (fun _ => false) then mu q x * F (cnt j x) else 0) := by
    rw [Finset.sum_sub_distrib, sum_mu_cnt q j m hj F, Finset.sum_ite_eq' Finset.univ (fun _ : Fin m => false)
      (fun x => mu q x * F (cnt j x))]
    simp [mu_zero, cnt_zero]
  rw [this]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x = (fun _ => false)
  · simp [hx]
  · simp only [hx, ite_false, sub_zero]
    exact mul_le_mul_of_nonneg_left (hh x hx) (mu_nonneg h0 h1 x)

lemma sum_excl_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {j m : ℕ} (hj : j ≤ m) (F : ℕ → ℝ)
    (h : (Fin m → Bool) → ℝ)
    (hh : ∀ x, x ≠ (fun _ => false) → F (cnt j x) ≤ h x) :
    R q j F - (1 - q) ^ m * F 0 ≤ ∑ x, mu q x * (if x = (fun _ => false) then 0 else h x) := by
  have : R q j F - (1 - q) ^ m * F 0 =
      ∑ x : Fin m → Bool, (mu q x * F (cnt j x) - if x = (fun _ => false) then mu q x * F (cnt j x) else 0) := by
    rw [Finset.sum_sub_distrib, sum_mu_cnt q j m hj F, Finset.sum_ite_eq' Finset.univ (fun _ : Fin m => false)
      (fun x => mu q x * F (cnt j x))]
    simp [mu_zero, cnt_zero]
  rw [this]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x = (fun _ => false)
  · simp [hx]
  · simp only [hx, ite_false, sub_zero]
    exact mul_le_mul_of_nonneg_left (hh x hx) (mu_nonneg h0 h1 x)


lemma cons_surj {n : ℕ} (x : Fin (n+1) → Bool) : ∃ (b : Bool) (x' : Fin n → Bool), x = Fin.cons b x' :=
  ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩

lemma cnt_le : ∀ (j m : ℕ), j ≤ m → ∀ x : Fin m → Bool, cnt j x ≤ j
  | 0, m, _, x => by simp [cnt]
  | j+1, 0, h, x => by omega
  | j+1, m+1, h, x => by
    obtain ⟨b, x', rfl⟩ := cons_surj x
    rw [cnt_cons_succ]
    have := cnt_le j m (by omega) x'
    split_ifs <;> omega

lemma prod_cnt (a b : ℝ) : ∀ (j m : ℕ), j ≤ m → ∀ x : Fin m → Bool,
    ∏ r : Fin m, (if r.val < j then (if x r = true then a else b) else 1) = a ^ cnt j x * b ^ (j - cnt j x)
  | 0, m, _, x => by simp [cnt]
  | j+1, 0, h, x => by omega
  | j+1, m+1, h, x => by
    obtain ⟨c, x', rfl⟩ := cons_surj x
    rw [Fin.prod_univ_succ, cnt_cons_succ]
    have ih := prod_cnt a b j m (by omega) x'
    have hle := cnt_le j m (by omega) x'
    have e : ∀ r : Fin m, (if (r.succ).val < j + 1 then (if (Fin.cons c x' : Fin (m+1) → Bool) r.succ = true then a else b) else 1)
        = (if r.val < j then (if x' r = true then a else b) else 1) := by
      intro r; simp [Fin.cons_succ]
    simp_rw [e]
    rw [ih]
    cases c <;> simp
    · have : j + 1 - cnt j x' = (j - cnt j x') + 1 := by omega
      rw [this, pow_succ]; ring
    · have : j + 1 - (1 + cnt j x') = j - cnt j x' := by omega
      rw [this, pow_add]; ring

/-- Sampling probability of paired configuration `x` from the circuit whose first `j` molecules are
corrected, with antibonding probability `p r` for molecule `r`, the rest at `η(π/4)`. -/
noncomputable def circProb (m j : ℕ) (p : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  (2:ℝ) ^ j / 2 ^ m * ∏ r : Fin m, (if r.val < j then (if x r = true then p r else 1 - p r) else 1)

lemma circProb_le {m j : ℕ} (hj : j ≤ m) {a b : ℝ} (hb0 : 0 ≤ b) (ha1 : a ≤ 1) (p : Fin m → ℝ)
    (hp : ∀ r, b ≤ p r ∧ p r ≤ a) (x : Fin m → Bool) :
    circProb m j p x ≤ ASQCI.H2Adv.Pjr m j (cnt j x) a b := by
  unfold circProb ASQCI.H2Adv.Pjr
  have hpos : (0:ℝ) ≤ 2 ^ j / 2 ^ m := by positivity
  have h1 : ∏ r : Fin m, (if r.val < j then (if x r = true then p r else 1 - p r) else 1)
      ≤ ∏ r : Fin m, (if r.val < j then (if x r = true then a else 1 - b) else 1) := by
    apply Finset.prod_le_prod₀
    · intro r _; split_ifs <;> linarith [(hp r).1, (hp r).2]
    · intro r _; split_ifs <;> linarith [(hp r).1, (hp r).2]
  rw [prod_cnt a (1 - b) j m hj x] at h1
  calc _ ≤ (2:ℝ) ^ j / 2 ^ m * (a ^ cnt j x * (1 - b) ^ (j - cnt j x)) := mul_le_mul_of_nonneg_left h1 hpos
    _ = _ := by ring


/-- circuit-0 sampling probability (initial state: molecule index `i` seeded with `s`). -/
noncomputable def circ0 {m : ℕ} (i : Fin m) (s u : ℝ) (x : Fin m → Bool) : ℝ :=
  u * (if x i = true then s else 1 - s)

lemma cnt_one {m : ℕ} (i : Fin m) (hi : i.val = 0) (x : Fin m → Bool) :
    cnt 1 x = if x i = true then 1 else 0 := by
  unfold cnt
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro r _ hr
    have : ¬ r.val < 1 := by
      intro h; apply hr; apply Fin.ext; omega
    simp [this]
  · simp

lemma R_one (q : ℝ) (F : ℕ → ℝ) : R q 1 F = (1 - q) * F 0 + q * F 1 := by
  simp [R, Finset.sum_range_succ]

lemma prodpow_le {A A' B B' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (hB : 0 ≤ B) (hBB : B ≤ B') (N0 N1 : ℕ) :
    A ^ N0 * B ^ N1 ≤ A' ^ N0 * B' ^ N1 :=
  mul_le_mul (pow_le_pow_left₀ hA hAA _) (pow_le_pow_left₀ hB hBB _) (pow_nonneg hB _)
    (pow_nonneg (hA.trans hAA) _)

lemma Pjr_le_one {m j c : ℕ} (hj : j ≤ m) {qlo qhi : ℝ} (hlo : 0 ≤ qlo) (hlh : qlo ≤ qhi) (hhi : qhi ≤ 1) :
    ASQCI.H2Adv.Pjr m j c qhi qlo ≤ 1 := by
  unfold ASQCI.H2Adv.Pjr
  have h2 : (2:ℝ) ^ j / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hj
  have h3 : qhi ^ c ≤ 1 := pow_le_one₀ (hlo.trans hlh) hhi
  have h4 : (1 - qlo) ^ (j - c) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h5 : 0 ≤ qhi ^ c := pow_nonneg (hlo.trans hlh) _
  have h6 : 0 ≤ (1 - qlo) ^ (j - c) := pow_nonneg (by linarith) _
  have h7 : (0:ℝ) ≤ 2 ^ j / 2 ^ m := by positivity
  calc (2:ℝ) ^ j / 2 ^ m * qhi ^ c * (1 - qlo) ^ (j - c)
      ≤ 1 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul h2 h3 h5 (by norm_num)) h4 h6 (by norm_num)
    _ = 1 := by norm_num

section bounds
variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
include hq0 hq1

/-- Pooled upper bound `U` (eqn:h2-reference-pool-upper), from the product sampling model. -/
theorem U_bound {m : ℕ} (i : Fin m) (hi : i.val = 0) {s u qlo qhi p : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hlo : 0 ≤ qlo) (hp : qlo ≤ p) (hp' : p ≤ qhi) (hhi : qhi ≤ 1) (N0 N1 : ℕ) :
    ∑ x : Fin m → Bool, mu q x * (if x = (fun _ => false) then 0 else
        (1 - circ0 i s u x) ^ N0 * (1 - u * (if x i = true then p else 1 - p)) ^ N1) ≤
      q * (1 - s * u) ^ N0 * (1 - qlo * u) ^ N1 +
      bmf q m * (1 - (1 - s) * u) ^ N0 * (1 - (1 - qhi) * u) ^ N1 := by
  have key := sum_excl_le hq0 hq1 (j := 1) (m := m) (by omega)
    (fun c => if c = 0 then (1 - (1 - s) * u) ^ N0 * (1 - (1 - qhi) * u) ^ N1
      else (1 - s * u) ^ N0 * (1 - qlo * u) ^ N1)
    (fun x => (1 - circ0 i s u x) ^ N0 * (1 - u * (if x i = true then p else 1 - p)) ^ N1) (by
      intro x _
      rw [cnt_one i hi x]
      unfold circ0
      by_cases hx : x i = true
      · simp only [hx, ite_true, one_ne_zero, ite_false]
        exact prodpow_le (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) _ _
      · simp only [hx, ite_false, Bool.false_eq_true, ite_true]
        exact prodpow_le (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) _ _)
  rw [R_one] at key
  simp only [ite_true, one_ne_zero, ite_false] at key
  unfold bmf
  refine le_trans key (le_of_eq ?_)
  ring


/-- Depth-0 single-circuit lower bound `L_0` (eqn:h2-reference-single-lower, j = 0). -/
theorem L0_bound {m : ℕ} (i : Fin m) (hi : i.val = 0) {s u : ℝ} (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (N : ℕ) :
    q * (1 - s * u) ^ N + bmf q m * (1 - (1 - s) * u) ^ N ≤
    ∑ x : Fin m → Bool, mu q x * (if x = (fun _ => false) then 0 else (1 - circ0 i s u x) ^ N) := by
  have key := sum_excl_ge hq0 hq1 (j := 1) (m := m) (by omega)
    (fun c => if c = 0 then (1 - (1 - s) * u) ^ N else (1 - s * u) ^ N)
    (fun x => (1 - circ0 i s u x) ^ N) (by
      intro x _
      rw [cnt_one i hi x]
      unfold circ0
      by_cases hx : x i = true
      · simp only [hx, ite_true, one_ne_zero, ite_false]
        exact le_of_eq (by ring_nf)
      · simp only [hx, ite_false, Bool.false_eq_true, ite_true]
        exact le_of_eq (by ring_nf))
  rw [R_one] at key
  simp only [ite_true, one_ne_zero, ite_false] at key
  unfold bmf
  refine le_trans (le_of_eq ?_) key
  ring

/-- Depth `j ≥ 1` single-circuit lower bound `L_j`: `Σ_r w_{jr} (1 - P⁺_{jr})^N`. -/
theorem Lj_bound {m j : ℕ} (hj : j ≤ m) {qlo qhi : ℝ} (hlo : 0 ≤ qlo) (hlh : qlo ≤ qhi) (hhi : qhi ≤ 1)
    (p : Fin m → ℝ) (hp : ∀ r, qlo ≤ p r ∧ p r ≤ qhi) (N : ℕ) :
    ∑ r ∈ Finset.range (j + 1), wjr q m j r * (1 - ASQCI.H2Adv.Pjr m j r qhi qlo) ^ N ≤
    ∑ x : Fin m → Bool, mu q x *
      (if x = (fun _ => false) then 0 else (1 - circProb m j p x) ^ N) := by
  have key := sum_excl_ge hq0 hq1 hj (fun r => (1 - ASQCI.H2Adv.Pjr m j r qhi qlo) ^ N)
    (fun x => (1 - circProb m j p x) ^ N) (by
      intro x _
      apply pow_le_pow_left₀ (by linarith [Pjr_le_one (c := cnt j x) hj hlo hlh hhi])
      linarith [circProb_le hj hlo hhi p hp x])
  have e : ∑ r ∈ Finset.range (j + 1), wjr q m j r * (1 - ASQCI.H2Adv.Pjr m j r qhi qlo) ^ N
      = R q j (fun r => (1 - ASQCI.H2Adv.Pjr m j r qhi qlo) ^ N) -
        (1 - q) ^ m * (1 - ASQCI.H2Adv.Pjr m j 0 qhi qlo) ^ N := by
    unfold wjr R
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ r ∈ Finset.range (j + 1), (if r = 0 then (1 - q) ^ m else 0) *
        (1 - ASQCI.H2Adv.Pjr m j r qhi qlo) ^ N = (1 - q) ^ m * (1 - ASQCI.H2Adv.Pjr m j 0 qhi qlo) ^ N := by
      simp_rw [ite_mul, zero_mul]
      simp [Finset.sum_ite_eq']
    rw [h2]
  rw [e]; exact key

end bounds


section bridge
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The omitted weight of a no-hit function on `Z` reduces to a sum over the paired configurations,
when the reference state is supported on the image of `zc`. -/
lemma omitW_eq_sum {m : ℕ} (zc : (Fin m → Bool) → Z) (hinj : Function.Injective zc)
    (g0 : EuclideanSpace ℂ Z) (hsupp : ∀ z, z ∉ Set.range zc → g0 z = 0) (f : Z → ℝ) :
    omitW f g0 = ∑ x : Fin m → Bool, f (zc x) * ‖g0 (zc x)‖ ^ 2 := by
  unfold omitW
  rw [← Finset.sum_image (f := fun z => f z * ‖g0 z‖ ^ 2) (s := Finset.univ) (g := zc)
    (fun a _ b _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  have : z ∉ Set.range zc := fun ⟨x, hx⟩ => hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  simp [hsupp z this]

end bridge


lemma circProb_one {m : ℕ} (i : Fin m) (hi : i.val = 0) (p : Fin m → ℝ) (x : Fin m → Bool) :
    circProb m 1 p x = um m * (if x i = true then p i else 1 - p i) := by
  unfold circProb
  rw [Finset.prod_eq_single i]
  · have : (2:ℝ) ^ 1 / 2 ^ m = um m := by
      unfold ASQCI.H2Alloc.um
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.2; omega⟩
      simp [pow_succ]
      field_simp
    have hlt : i.val < 1 := by omega
    rw [ite_eq_left hlt, this]
  · intro r _ hr
    have : ¬ r.val < 1 := by intro h; apply hr; apply Fin.ext; omega
    simp [this]
  · simp

/-- **Finite-coupling pooling threshold with the sampling model discharged.**
Version of `pooling_threshold` in which the group bounds `U(ε)`, `L_j(ε)` are no longer hypotheses but are
derived from the product sampling model of Appendix C.2.  Remaining hypotheses (labelled):
* (config model) `zc` embeds the paired configurations `x ∈ {0,1}^m` into `Z`; `P0.g` is supported on them with
  `|g⁰(z(x))|² = q^{|x|}(1-q)^{m-|x|}`; the all-bonding `x = 0` is the initial set `S_0` (no-hit function 0 there);
* (ADAPT trajectory, hypothesis here; see `H2Traj.trajectory`) circuit `j ≥ 1` has the first `j` molecules (after relabeling) corrected with
  antibonding probabilities `p j r ∈ [q_-(ε), q_+(ε)]` and the rest at `η(π/4)`; circuit 0 is the seed state;
  only `C_0, C_1` are sampled (`N_0 + N_1 = N_tot`), every single circuit gets `N_tot` shots;
* radius: `ε*` additionally `< J`, `< δ/2` (selection radius) so that `0 < q_- ≤ q_+ < 1/2`. -/
theorem pooling_threshold_model {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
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
        P.width * omitW fp P.g /
          (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs0, h1, h2, h3, D, hD⟩ := pooling_threshold hJ hd hm hs hs1 hDl hw hρ hρD hV hVn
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
      exact U_bound hq0' hq1' ⟨0, by omega⟩ i0 (by linarith) hs1.le hu0.le hu1 hqm0.le (hp 1 _).1 (hp 1 _).2 hqp1 N0 (N - N0)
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
        have := L0_bound hq0' hq1' ⟨0, by omega⟩ i0 (s := s) (u := um m) (by linarith) hs1.le hu0.le hu1 N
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
end H2Group
end ASQCI
