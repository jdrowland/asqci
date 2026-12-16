import Mathlib

namespace ASQCI
namespace StarAdapt

open Finset Real

/-! # ADAPT trajectory on the star family (paper App. C.1)

One-excitation sector of the star Hamiltonian, basis `z_0` (hub), `z_1..z_p` (leaves).
Vectors are real functions `ℕ → ℝ`, only indices `0..p` matter. We show that ADAPT-QCI (Algorithm 2)
with exact global reoptimization selects the generators `A_{0,1}, A_{0,2}, …` in order and that the
depth-`j` state is `±ψ_j` (`trajectory`). Global reoptimization is assumed directly as `IsGlobalOpt`;
the safeguard branch of Algorithm 2 is not modeled for the star family. -/

/-- hopping `t_1 = 1`, `t_i = 1 - i/(2p)` (i ≥ 2). -/
noncomputable def tS (p i : ℕ) : ℝ := if i = 1 then 1 else 1 - (i:ℝ) / (2 * p)
/-- leaf energies `d_1 = 8p`, `d_i = 1`. -/
noncomputable def dS (p i : ℕ) : ℝ := if i = 1 then 8 * (p:ℝ) else 1

/-- sector inner product on `z_0..z_p`. -/
noncomputable def ip (p : ℕ) (u v : ℕ → ℝ) : ℝ := ∑ m ∈ range (p+1), u m * v m

/-- `H_n` restricted to the one-excitation sector (`Q = 1`, so `(p+1)(Q-I)^2 = 0`):
`<z_0|H|z_0> = 0`, `<z_i|H|z_i> = d_i`, `<z_0|H|z_i> = -t_i`. -/
noncomputable def Hop (p : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun m =>
  if m = 0 then -∑ i ∈ Icc 1 p, tS p i * v i
  else if m ≤ p then dS p m * v m - tS p m * v 0 else 0

/-- `A_{ik} = a_k^† a_i - a_i^† a_k` on the sector: `z_i ↦ z_k`, `z_k ↦ -z_i`. -/
def Aop (i k : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun m =>
  if m = k then v i else if m = i then -v k else 0

/-- `e^{θ A_{ik}}` on the sector (rotation in the `(i,k)` plane). -/
noncomputable def rot (i k : ℕ) (θ : ℝ) (v : ℕ → ℝ) : ℕ → ℝ := fun m =>
  if m = i then Real.cos θ * v i - Real.sin θ * v k
  else if m = k then Real.sin θ * v i + Real.cos θ * v k else v m

/-- `<v, H v>` -/
noncomputable def energy (p : ℕ) (v : ℕ → ℝ) : ℝ := ip p v (Hop p v)

/-- ADAPT gradient `<v|[H,A_{ik}]|v>` -/
noncomputable def grad (p i k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ip p v (Hop p (Aop i k v)) - ip p v (Aop i k (Hop p v))

/-- basis state `z_0` -/
def e0 : ℕ → ℝ := fun m => if m = 0 then 1 else 0

lemma sum_range_split (p : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ range (p+1), f m = f 0 + ∑ i ∈ Icc 1 p, f i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

lemma tS_pos {p i : ℕ} (hp : 1 ≤ p) (_hi1 : 1 ≤ i) (hip : i ≤ p) : 1/2 ≤ tS p i := by
  unfold tS
  split_ifs with h
  · norm_num
  · have hp' : (0:ℝ) < p := by exact_mod_cast hp
    have : (i:ℝ) ≤ p := by exact_mod_cast hip
    have hq : (i:ℝ) / (2 * p) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

lemma tS_le_one {p i : ℕ} (hi1 : 1 ≤ i) : tS p i ≤ 1 := by
  unfold tS
  split_ifs with h
  · exact le_rfl
  · have : (0:ℝ) ≤ (i:ℝ) / (2 * p) := by positivity
    linarith

lemma dS_ge {p i : ℕ} (hp : 1 ≤ p) : 1 ≤ dS p i := by
  unfold dS
  split_ifs
  · have : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  · exact le_rfl

/-- strictly decreasing couplings on leaves -/
lemma tS_strictAnti {p i k : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (hik : i < k) : tS p k < tS p i := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hk : k ≠ 1 := by omega
  have hik' : (i:ℝ) < k := by exact_mod_cast hik
  unfold tS
  rw [ite_eq_right hk]
  by_cases h : i = 1
  · rw [ite_eq_left h]
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have : (0:ℝ) < (k:ℝ) / (2*p) := by positivity
    linarith
  · rw [ite_eq_right h]
    have : (i:ℝ)/(2*p) < k/(2*p) := by gcongr
    linarith


/-! ### Secular equation -/

/-- `∑_{i ≤ j} t_i²/(d_i + x)` -/
noncomputable def Ssum (p j : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + x)

/-- `x` is a nonnegative solution of `x = ∑_{i≤j} t_i²/(d_i+x)` (Eqn star-secular-equation) -/
def IsRoot (p j : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x = Ssum p j x

lemma Ssum_anti {p j : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Ssum p j b ≤ Ssum p j a := by
  unfold Ssum
  apply Finset.sum_le_sum
  intro i _
  have h1 := dS_ge (p := p) (i := i) hp
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

lemma Ssum_nonneg (p j : ℕ) (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ssum p j x := by
  unfold Ssum
  apply Finset.sum_nonneg
  intro i _
  have h1 := dS_ge (p := p) (i := i) hp
  positivity

lemma root_unique {p j : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : IsRoot p j a) (hb : IsRoot p j b) : a = b := by
  by_contra hne
  wlog h : a < b generalizing a b
  · exact this hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne))
  have h1 := Ssum_anti (j := j) hp ha.1 h.le
  have := ha.2; have := hb.2
  linarith

lemma exists_root {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : ∃ x, IsRoot p j x := by
  set T : ℝ := ∑ i ∈ Icc 1 j, tS p i ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : Ssum p j (T+1) ≤ T := by
    unfold Ssum
    apply Finset.sum_le_sum
    intro i _
    have h1 := dS_ge (p := p) (i := i) hp
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (tS p i)]
  have hcont : ContinuousOn (fun x => Ssum p j x - x) (Set.Icc 0 (T+1)) := by
    apply ContinuousOn.sub _ continuousOn_id
    show ContinuousOn (fun x => ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + x)) _
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro x hx
    have h1 := dS_ge (p := p) (i := i) hp
    have := hx.1
    exact (by linarith : 0 < dS p i + x).ne'
  have h0 : 0 ≤ Ssum p j 0 := Ssum_nonneg p j hp le_rfl
  have hmem : (0:ℝ) ∈ Set.Icc ((fun x => Ssum p j x - x) (T+1)) ((fun x => Ssum p j x - x) 0) := by
    constructor <;> simp only <;> linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by linarith : (0:ℝ) ≤ T+1) hcont hmem
  exact ⟨x, hx.1, by simp only at hx0; linarith⟩

lemma existsUnique_root {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : ∃! x, IsRoot p j x := by
  obtain ⟨x, hx⟩ := exists_root hp j
  exact ⟨x, hx, fun y hy => root_unique hp hy hx⟩

/-- `x_j`: the root of the secular equation on the hub and first `j` leaves (`x_0 = 0`). -/
noncomputable def xr (p j : ℕ) : ℝ :=
  if hp : 1 ≤ p then Classical.choose (existsUnique_root hp j).exists else 0

lemma xr_isRoot {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : IsRoot p j (xr p j) := by
  unfold xr; rw [dite_eq_left hp]
  exact Classical.choose_spec (existsUnique_root hp j).exists

lemma xr_zero {p : ℕ} (hp : 1 ≤ p) : xr p 0 = 0 := by
  have h := (xr_isRoot hp 0).2
  simpa [Ssum] using h

lemma xr_nonneg {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : 0 ≤ xr p j := (xr_isRoot hp j).1

lemma xr_pos {p j : ℕ} (hp : 1 ≤ p) (hj : 1 ≤ j) : 0 < xr p j := by
  have h := xr_isRoot hp j
  have h1 : 0 < Ssum p j (xr p j) := by
    unfold Ssum
    apply Finset.sum_pos'
    · intro i _
      have h1 := dS_ge (p := p) (i := i) hp
      have := h.1
      positivity
    · refine ⟨1, by simp; omega, ?_⟩
      have h1 := dS_ge (p := p) (i := 1) hp
      have := h.1
      have := tS_pos hp (le_refl 1) hp
      have : 0 < tS p 1 := by linarith
      positivity
  linarith [h.2]

/-- monotone in `j` (for `j+1 ≤ p`) -/
lemma xr_lt_succ {p j : ℕ} (hp : 1 ≤ p) (hj : j + 1 ≤ p) : xr p j < xr p (j+1) := by
  have ha := xr_isRoot hp j
  have hb := xr_isRoot hp (j+1)
  by_contra hlt
  push Not at hlt
  have h1 := Ssum_anti (j := j+1) hp hb.1 hlt
  have hs : Ssum p (j+1) (xr p j) = Ssum p j (xr p j) + tS p (j+1) ^ 2 / (dS p (j+1) + xr p j) := by
    unfold Ssum
    rw [show Icc 1 (j+1) = insert (j+1) (Icc 1 j) from by
      ext m; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp)]
    ring
  have h2 : 0 < tS p (j+1) ^ 2 / (dS p (j+1) + xr p j) := by
    have h3 := dS_ge (p := p) (i := j+1) hp
    have := ha.1
    have := tS_pos hp (by omega : 1 ≤ j+1) hj
    have : 0 < tS p (j+1) := by linarith
    positivity
  have := ha.2; have := hb.2
  linarith

/-- `x_j² ≤ j ≤ p` (hence `x_j ≤ √p`) -/
lemma xr_sq_le {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hjp : j ≤ p) : xr p j ^ 2 ≤ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [xr_zero hp]
  have hx := xr_pos hp hj
  have h := (xr_isRoot hp j).2
  have : xr p j * xr p j ≤ ∑ i ∈ Icc 1 j, (1:ℝ) := by
    calc xr p j * xr p j = ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + xr p j) * xr p j := by
          have h' : xr p j * xr p j = Ssum p j (xr p j) * xr p j := by rw [← h]
          rw [h']; unfold Ssum; rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Icc 1 j, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have h1 := dS_ge (p := p) (i := i) hp
          rw [div_mul_eq_mul_div, div_le_one (by linarith)]
          have : tS p i ^ 2 ≤ 1 := by
            have := tS_le_one (p := p) (i := i) (by simp at hi; omega)
            have h0 : 0 ≤ tS p i := by
              have := tS_pos hp (by simp at hi; omega : 1 ≤ i) (by simp at hi; omega : i ≤ p)
              linarith
            nlinarith
          nlinarith
  simpa [sq] using this

/-! ### The states `ψ_j` -/

/-- `α_j^{-2} = 1 + ∑ t_i²/(d_i+x_j)²` -/
noncomputable def alph (p j : ℕ) : ℝ :=
  1 / Real.sqrt (1 + ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2)

/-- Eqn star-states: `ψ_j = α_j (z_0 + ∑_{i≤j} t_i/(d_i+x_j) z_i)` -/
noncomputable def psi (p j : ℕ) : ℕ → ℝ := fun m =>
  if m = 0 then alph p j else if m ≤ j then alph p j * (tS p m / (dS p m + xr p j)) else 0

lemma psi_zero (p j : ℕ) : psi p j 0 = alph p j := by simp [psi]
lemma psi_leaf {p j m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ j) :
    psi p j m = alph p j * (tS p m / (dS p m + xr p j)) := by
  unfold psi; rw [ite_eq_right (by omega), ite_eq_left h2]
lemma psi_big {p j m : ℕ} (h : j < m) : psi p j m = 0 := by
  unfold psi; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma sumsq_bound {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 ≤ xr p j / (1 + xr p j) := by
  have hx := xr_nonneg hp j
  have h := (xr_isRoot hp j).2
  have : ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 ≤ ∑ i ∈ Icc 1 j, (tS p i ^ 2 / (dS p i + xr p j)) / (1 + xr p j) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := dS_ge (p := p) (i := i) hp
    rw [div_pow, div_div, sq]
    apply div_le_div_of_nonneg_left (mul_self_nonneg _) (by positivity) 
    nlinarith
  refine this.trans (le_of_eq ?_)
  rw [← Finset.sum_div]
  have e : ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + xr p j) = xr p j := h.symm
  rw [e]

lemma alph_pos {p : ℕ} (_hp : 1 ≤ p) (j : ℕ) : 0 < alph p j := by
  unfold alph; positivity

lemma alph_sq {p : ℕ} (_hp : 1 ≤ p) (j : ℕ) :
    alph p j ^ 2 * (1 + ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2) = 1 := by
  unfold alph
  have : 0 ≤ 1 + ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 :=
    by positivity
  rw [div_pow, Real.sq_sqrt this]
  have : 0 < 1 + ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 := by positivity
  field_simp

/-- `α_j² ≥ 1/2` -/
lemma alph_sq_ge {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : 1/2 ≤ alph p j ^ 2 := by
  have h1 := alph_sq hp j
  have h2 := sumsq_bound hp j
  have hx := xr_nonneg hp j
  have h3 : xr p j / (1 + xr p j) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h0 := alph_pos hp j
  nlinarith [sq_nonneg (alph p j)]

lemma alph_le_one {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : alph p j ≤ 1 := by
  have h1 := alph_sq hp j
  have h0 := alph_pos hp j
  have : 0 ≤ ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith

/-- every visited leaf amplitude is below the hub's: `t_i/(d_i+x_j) < 1` for `1 ≤ i ≤ p` -/
lemma amp_lt_one {p i j : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (hip : i ≤ p) :
    tS p i / (dS p i + xr p j) < 1 := by
  have h1 := dS_ge (p := p) (i := i) hp
  have h2 := tS_le_one (p := p) hi
  have h3 := xr_nonneg hp j
  rw [div_lt_one (by linarith)]
  have := tS_pos hp hi hip
  by_contra hcon
  push Not at hcon
  have : dS p i + xr p j ≤ tS p i := hcon
  -- d ≥ 1 ≥ t, equality needs x = 0 and d = 1 = t
  by_cases hi1 : i = 1
  · subst hi1
    have e1 : tS p 1 = 1 := by simp [tS]
    have e2 : dS p 1 = 8 * (p:ℝ) := by simp [dS]
    have : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  · have e2 : dS p i = 1 := by simp [dS, hi1]
    have : tS p i = 1 - (i:ℝ) / (2 * p) := by simp [tS, hi1]
    have : (0:ℝ) < (i:ℝ) / (2 * p) := by
      have : (0:ℝ) < i := by exact_mod_cast hi
      have : (0:ℝ) < p := by exact_mod_cast hp
      positivity
    linarith

lemma ip_psi_self {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) : ip p (psi p j) (psi p j) = 1 := by
  unfold ip
  rw [sum_range_split, psi_zero]
  have hsub : ∑ i ∈ Icc 1 p, psi p j i * psi p j i = ∑ i ∈ Icc 1 j, psi p j i * psi p j i := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hj)
    intro i hi1 hi
    have : j < i := by simp at hi hi1; omega
    simp [psi_big this]
  rw [hsub]
  have : ∑ i ∈ Icc 1 j, psi p j i * psi p j i =
      alph p j ^ 2 * ∑ i ∈ Icc 1 j, (tS p i / (dS p i + xr p j)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    rw [psi_leaf hi.1 hi.2]; ring
  rw [this]
  have := alph_sq hp j
  nlinarith


/-! ### `ψ_j` is the eigenvector, and the ground state of the visited block -/

lemma sum_Icc_support {p j : ℕ} (hj : j ≤ p) (f : ℕ → ℝ) (hf : ∀ i, j < i → f i = 0) :
    ∑ i ∈ Icc 1 p, f i = ∑ i ∈ Icc 1 j, f i := by
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hj)
  intro i hi1 hi
  apply hf
  simp at hi hi1; omega

lemma hub_sum {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) :
    ∑ i ∈ Icc 1 p, tS p i * psi p j i = alph p j * xr p j := by
  rw [sum_Icc_support hj _ (fun i hi => by simp [psi_big hi])]
  have h := (xr_isRoot hp j).2
  have : ∑ i ∈ Icc 1 j, tS p i * psi p j i = alph p j * Ssum p j (xr p j) := by
    unfold Ssum; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    rw [psi_leaf hi.1 hi.2]; ring
  rw [this, ← h]

/-- eigen-equation on visited sites -/
lemma Hpsi_visited {p j m : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (hm : m ≤ j) :
    Hop p (psi p j) m = - xr p j * psi p j m := by
  unfold Hop
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [ite_eq_left rfl, hub_sum hp hj, psi_zero]; ring
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), psi_leaf hm0 hm, psi_zero]
    have h1 := dS_ge (p := p) (i := m) hp
    have h2 := xr_nonneg hp j
    have : dS p m + xr p j ≠ 0 := by linarith
    field_simp
    ring

/-- on unvisited leaves `(Hψ_j)_ℓ = -t_ℓ α_j` -/
lemma Hpsi_unvisited {p j m : ℕ} (_hp : 1 ≤ p) (hj : j < m) (hmp : m ≤ p) :
    Hop p (psi p j) m = - tS p m * alph p j := by
  unfold Hop
  rw [ite_eq_right (by omega), ite_eq_left hmp, psi_big hj, psi_zero]; ring

lemma psi_mul_Hpsi {p j m : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (_hmp : m ≤ p) :
    psi p j m * Hop p (psi p j) m = - xr p j * (psi p j m * psi p j m) := by
  by_cases hm : m ≤ j
  · rw [Hpsi_visited hp hj hm]; ring
  · rw [psi_big (by omega)]; ring

/-- Rayleigh energy of `ψ_j` is `-x_j` -/
lemma energy_psi {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) : energy p (psi p j) = - xr p j := by
  unfold energy ip
  rw [Finset.sum_congr rfl (fun m hm => psi_mul_Hpsi hp hj (by simp at hm; omega)), ← Finset.mul_sum]
  have := ip_psi_self hp hj
  unfold ip at this
  rw [this]; ring

/-- Completing the square (exact identity): for `v` supported on `0..j`,
`<v,Hv> + x_j <v,v> = ∑_{i≤j} (d_i+x_j)(v_i - t_i v_0/(d_i+x_j))²`. -/
lemma block_quad {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (v : ℕ → ℝ) (hv : ∀ m, j < m → v m = 0) :
    energy p v + xr p j * ip p v v =
      ∑ i ∈ Icc 1 j, (dS p i + xr p j) * (v i - tS p i * v 0 / (dS p i + xr p j)) ^ 2 := by
  have hroot := (xr_isRoot hp j).2
  have hx := xr_nonneg hp j
  have hpos : ∀ i ∈ Icc 1 j, 0 < dS p i + xr p j := by
    intro i _; have := dS_ge (p := p) (i := i) hp; linarith
  unfold energy ip
  rw [sum_range_split, sum_range_split]
  have hH0 : Hop p v 0 = -∑ i ∈ Icc 1 p, tS p i * v i := by simp [Hop]
  have hHi : ∀ i ∈ Icc 1 p, Hop p v i = dS p i * v i - tS p i * v 0 := by
    intro i hi; simp at hi
    unfold Hop; rw [ite_eq_right (by omega), ite_eq_left hi.2]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hHi i hi])]
  rw [hH0, sum_Icc_support hj (fun i => v i * (dS p i * v i - tS p i * v 0)) (fun i hi => by simp [hv i hi]),
      sum_Icc_support hj (fun i => tS p i * v i) (fun i hi => by simp [hv i hi]),
      sum_Icc_support hj (fun i => v i * v i) (fun i hi => by simp [hv i hi])]
  have e1 : xr p j * (v 0 * v 0) = ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + xr p j) * (v 0 * v 0) := by
    rw [← Finset.sum_mul]
    have : ∑ i ∈ Icc 1 j, tS p i ^ 2 / (dS p i + xr p j) = xr p j := hroot.symm
    rw [this]
  have e2 : ∀ i ∈ Icc 1 j, (dS p i + xr p j) * (v i - tS p i * v 0 / (dS p i + xr p j)) ^ 2 =
      v i * (dS p i * v i - tS p i * v 0) - v 0 * (tS p i * v i) + xr p j * (v i * v i)
        + tS p i ^ 2 / (dS p i + xr p j) * (v 0 * v 0) := by
    intro i hi
    have := (hpos i hi).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_add, e1, ← Finset.sum_mul]
  ring


lemma block_ge {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (v : ℕ → ℝ) (hv : ∀ m, j < m → v m = 0)
    (hn : ip p v v = 1) : - xr p j ≤ energy p v := by
  have h := block_quad hp hj v hv
  have : 0 ≤ ∑ i ∈ Icc 1 j, (dS p i + xr p j) * (v i - tS p i * v 0 / (dS p i + xr p j)) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    have := dS_ge (p := p) (i := i) hp
    have := xr_nonneg hp j
    positivity
  rw [hn] at h
  linarith

lemma psi_support {p j : ℕ} : ∀ m, j < m → psi p j m = 0 := fun _m hm => psi_big hm

/-- the minimizers of the energy over unit vectors on the visited block are exactly `±ψ_j` -/
lemma block_min_unique {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (v : ℕ → ℝ) (hv : ∀ m, j < m → v m = 0)
    (hn : ip p v v = 1) (he : energy p v = - xr p j) : v = psi p j ∨ v = -psi p j := by
  have h := block_quad hp hj v hv
  rw [hn, he] at h
  have hsum : ∑ i ∈ Icc 1 j, (dS p i + xr p j) * (v i - tS p i * v 0 / (dS p i + xr p j)) ^ 2 = 0 := by
    linarith
  have hnn : ∀ i ∈ Icc 1 j, 0 ≤ (dS p i + xr p j) * (v i - tS p i * v 0 / (dS p i + xr p j)) ^ 2 := by
    intro i _
    have := dS_ge (p := p) (i := i) hp
    have := xr_nonneg hp j
    positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  set c := v 0 / alph p j with hc
  have ha := alph_pos hp j
  have hvc : ∀ m, v m = c * psi p j m := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; rw [psi_zero, hc]; field_simp
    by_cases hmj : m ≤ j
    · have hm1 : 1 ≤ m := by omega
      have h1 := hz m (by simp; omega)
      have hd : 0 < dS p m + xr p j := by
        have := dS_ge (p := p) (i := m) hp
        have := xr_nonneg hp j
        linarith
      have h2 : v m - tS p m * v 0 / (dS p m + xr p j) = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
      rw [psi_leaf hm1 hmj, hc]
      have : v m = tS p m * v 0 / (dS p m + xr p j) := by linarith
      rw [this]; field_simp
    · rw [hv m (by omega), psi_big (by omega)]; ring
  have hc2 : c ^ 2 = 1 := by
    have : ip p v v = c ^ 2 * ip p (psi p j) (psi p j) := by
      unfold ip; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; rw [hvc m]; ring
    rw [ip_psi_self hp hj] at this
    linarith
  rcases sq_eq_one_iff.mp hc2 with h | h
  · left; funext m; rw [hvc m, h]; ring
  · right; funext m; rw [hvc m, h]; simp


/-! ### Gradients -/

lemma ip_Aop {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) (u w : ℕ → ℝ) :
    ip p u (Aop i k w) = u k * w i - u i * w k := by
  unfold ip Aop
  have : ∀ m, u m * (if m = k then w i else if m = i then -w k else 0) =
      (if m = k then u m * w i else 0) + (if m = i then u m * (-w k) else 0) := by
    intro m
    by_cases h1 : m = k
    · have h2 : m ≠ i := fun h => hik (h.symm.trans h1)
      subst h1
      simp [hik.symm]
    · by_cases h2 : m = i
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun m _ => this m), Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range (p+1)) k, Finset.sum_ite_eq' (range (p+1)) i]
  simp [Finset.mem_range, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hk]
  ring

lemma ip_symm {p : ℕ} (u w : ℕ → ℝ) : ip p u (Hop p w) = ip p (Hop p u) w := by
  unfold ip
  rw [sum_range_split, sum_range_split]
  have hH0 : ∀ v : ℕ → ℝ, Hop p v 0 = -∑ i ∈ Icc 1 p, tS p i * v i := by intro v; simp [Hop]
  have hHi : ∀ v : ℕ → ℝ, ∀ i ∈ Icc 1 p, Hop p v i = dS p i * v i - tS p i * v 0 := by
    intro v i hi; simp at hi
    unfold Hop; rw [ite_eq_right (by omega), ite_eq_left hi.2]
  have L : ∑ i ∈ Icc 1 p, u i * Hop p w i = ∑ i ∈ Icc 1 p, u i * (dS p i * w i - tS p i * w 0) :=
    Finset.sum_congr rfl (fun i hi => by rw [hHi w i hi])
  have R : ∑ i ∈ Icc 1 p, Hop p u i * w i = ∑ i ∈ Icc 1 p, (dS p i * u i - tS p i * u 0) * w i :=
    Finset.sum_congr rfl (fun i hi => by rw [hHi u i hi])
  rw [L, R, hH0, hH0]
  have key : ∑ i ∈ Icc 1 p, u i * (dS p i * w i - tS p i * w 0) =
      ∑ i ∈ Icc 1 p, (dS p i * u i - tS p i * u 0) * w i + (u 0 * ∑ i ∈ Icc 1 p, tS p i * w i
        - w 0 * ∑ i ∈ Icc 1 p, tS p i * u i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [key]
  ring

/-- closed form of the ADAPT gradient (real sector): `<v|[H,A_{ik}]|v> = 2((Hv)_k v_i - (Hv)_i v_k)` -/
lemma grad_eq {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) (v : ℕ → ℝ) :
    grad p i k v = 2 * (Hop p v k * v i - Hop p v i * v k) := by
  unfold grad
  rw [ip_symm, ip_Aop hik hi hk, ip_Aop hik hi hk]
  ring

lemma Hop_neg (p : ℕ) (v : ℕ → ℝ) : Hop p (-v) = -Hop p v := by
  funext m; simp only [Hop, Pi.neg_apply]
  split_ifs <;> simp [Finset.sum_neg_distrib]
  ring

lemma grad_neg {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) (v : ℕ → ℝ) :
    grad p i k (-v) = grad p i k v := by
  rw [grad_eq hik hi hk, grad_eq hik hi hk, Hop_neg]; simp

lemma psi_nonneg {p j m : ℕ} (hp : 1 ≤ p) (hmp : m ≤ p) : 0 ≤ psi p j m := by
  unfold psi
  split_ifs
  · exact (alph_pos hp j).le
  · have := alph_pos hp j
    have h1 := dS_ge (p := p) (i := m) hp
    have h2 := xr_nonneg hp j
    have h3 := tS_pos hp (by omega : 1 ≤ m) hmp
    positivity
  · exact le_rfl

lemma psi_le_alph {p j m : ℕ} (hp : 1 ≤ p) (hmp : m ≤ p) : psi p j m ≤ alph p j := by
  by_cases h0 : m = 0
  · subst h0; rw [psi_zero]
  by_cases hj : m ≤ j
  · rw [psi_leaf (by omega) hj]
    have := amp_lt_one (p := p) (j := j) hp (by omega : 1 ≤ m) hmp
    have := alph_pos hp j
    nlinarith
  · rw [psi_big (by omega)]; exact (alph_pos hp j).le

lemma psi_lt_alph {p j m : ℕ} (hp : 1 ≤ p) (hm0 : 1 ≤ m) (hmp : m ≤ p) : psi p j m < alph p j := by
  by_cases hj : m ≤ j
  · rw [psi_leaf hm0 hj]
    have := amp_lt_one (p := p) (j := j) hp hm0 hmp
    have := alph_pos hp j
    nlinarith
  · rw [psi_big (by omega)]; exact alph_pos hp j

/-- gradient between visited sites vanishes -/
lemma grad_psi_visited {p j i k : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (hik : i < k) (hk : k ≤ j) :
    grad p i k (psi p j) = 0 := by
  rw [grad_eq (by omega) (by omega) (by omega), Hpsi_visited hp hj hk, Hpsi_visited hp hj (by omega)]
  ring

lemma grad_psi_unvisited {p j i k : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) (hik : i < k) (hjk : j < k)
    (hkp : k ≤ p) (hij : i ≤ j) :
    grad p i k (psi p j) = -2 * tS p k * alph p j * psi p j i := by
  rw [grad_eq (by omega) (by omega) hkp, Hpsi_unvisited hp hjk hkp, psi_big hjk,
    Hpsi_visited hp hj hij]
  ring

lemma grad_psi_both {p j i k : ℕ} (_hp : 1 ≤ p) (_hj : j ≤ p) (hik : i < k) (hji : j < i) (hkp : k ≤ p) :
    grad p i k (psi p j) = 0 := by
  rw [grad_eq (by omega) (by omega) hkp, psi_big hji, psi_big (by omega)]
  ring

/-- Selection: at `±ψ_j` (`j < p`), the unique pool element of maximal `|gradient|` is `A_{0,j+1}`,
whose gradient magnitude is `2 t_{j+1} α_j²`. -/
theorem grad_selection {p j : ℕ} (hp : 1 ≤ p) (hjp : j < p) :
    |grad p 0 (j+1) (psi p j)| = 2 * tS p (j+1) * alph p j ^ 2 ∧
    ∀ i k, i < k → k ≤ p → (i, k) ≠ (0, j+1) →
      |grad p i k (psi p j)| < 2 * tS p (j+1) * alph p j ^ 2 := by
  have ha := alph_pos hp j
  have ht := tS_pos hp (by omega : 1 ≤ j+1) (by omega : j+1 ≤ p)
  have hpos : 0 < 2 * tS p (j+1) * alph p j ^ 2 := by positivity
  constructor
  · rw [grad_psi_unvisited hp hjp.le (by omega) (by omega) (by omega) (by omega), psi_zero]
    rw [show -2 * tS p (j+1) * alph p j * alph p j = -(2 * tS p (j+1) * alph p j ^ 2) by ring,
      abs_neg, abs_of_pos hpos]
  · intro i k hik hkp hne
    by_cases hkj : k ≤ j
    · rw [grad_psi_visited hp hjp.le hik hkj]; simpa using hpos
    by_cases hji : j < i
    · rw [grad_psi_both hp hjp.le hik hji hkp]; simpa using hpos
    push Not at hkj hji
    have hjk : j < k := by omega
    rw [grad_psi_unvisited hp hjp.le hik hjk hkp hji]
    have htk := tS_pos hp (by omega : 1 ≤ k) hkp
    have htk' : tS p k ≤ tS p (j+1) := by
      rcases Nat.eq_or_lt_of_le (by omega : j + 1 ≤ k) with h | h
      · rw [h]
      · exact (tS_strictAnti hp (by omega) h).le
    have hpsi0 := psi_nonneg (p := p) (j := j) hp (by omega : i ≤ p)
    have : |-2 * tS p k * alph p j * psi p j i| = 2 * tS p k * alph p j * psi p j i := by
      rw [show -2 * tS p k * alph p j * psi p j i = -(2 * tS p k * alph p j * psi p j i) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [this]
    by_cases hi0 : i = 0
    · subst hi0
      rw [psi_zero]
      have hk1 : j + 1 < k := by
        rcases Nat.eq_or_lt_of_le (by omega : j + 1 ≤ k) with h | h
        · exact absurd (by rw [h]) hne
        · exact h
      have := tS_strictAnti hp (by omega : 1 ≤ j+1) hk1
      nlinarith [mul_pos ha ha]
    · have := psi_lt_alph (p := p) (j := j) hp (by omega : 1 ≤ i) (by omega)
      have h5 : 2 * tS p k * alph p j * psi p j i ≤ 2 * tS p k * alph p j * alph p j := by
        apply mul_le_mul_of_nonneg_left this.le (by positivity)
      have h6 : 2 * tS p k * alph p j * psi p j i < 2 * tS p k * alph p j * alph p j := by
        apply mul_lt_mul_of_pos_left this (by positivity)
      nlinarith [mul_pos ha ha]


/-! ### Residual, pool condition, `‖A‖ = 1`, `E_init` -/

/-- `‖(H - E I) v‖²` on the sector -/
noncomputable def resid2 (p : ℕ) (E : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range (p+1), (Hop p v m - E * v m) ^ 2

lemma energy_neg (p : ℕ) (v : ℕ → ℝ) : energy p (-v) = energy p v := by
  unfold energy ip; rw [Hop_neg]; simp

lemma resid2_neg (p : ℕ) (E : ℝ) (v : ℕ → ℝ) : resid2 p E (-v) = resid2 p E v := by
  unfold resid2; rw [Hop_neg]
  apply Finset.sum_congr rfl; intro m _; simp; ring

/-- residual formula: `‖(H - E_j I)ψ_j‖² = α_j² ∑_{ℓ>j} t_ℓ²` -/
theorem resid2_psi {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ p) :
    resid2 p (energy p (psi p j)) (psi p j) = alph p j ^ 2 * ∑ l ∈ Icc (j+1) p, tS p l ^ 2 := by
  unfold resid2
  rw [energy_psi hp hj]
  have : ∀ m ∈ range (p+1), (Hop p (psi p j) m - -xr p j * psi p j m) ^ 2 =
      if j < m then (alph p j) ^ 2 * tS p m ^ 2 else 0 := by
    intro m hm
    have hmp : m ≤ p := by simp at hm; omega
    by_cases h : j < m
    · rw [ite_eq_left h, Hpsi_unvisited hp h hmp, psi_big h]; ring
    · rw [ite_eq_right h, Hpsi_visited hp hj (by omega)]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  have hf : (range (p+1)).filter (fun m => j < m) = Icc (j+1) p := by
    ext m; simp [Finset.mem_Icc]; omega
  rw [hf, ← Finset.mul_sum]

/-- Pool condition (Eqn adapt-pool-condition) with `κ = 1/(2p)` at `ψ_j`, `0 ≤ j < p`:
the pool element `A_{0,j+1}` has `|g|² ≥ 4κ ‖(H-E_j)ψ_j‖²`. -/
theorem pool_condition {p j : ℕ} (hp : 1 ≤ p) (hjp : j < p) :
    4 * (1 / (2 * (p:ℝ))) * resid2 p (energy p (psi p j)) (psi p j) ≤ (grad p 0 (j+1) (psi p j)) ^ 2 := by
  rw [resid2_psi hp hjp.le]
  obtain ⟨h1, -⟩ := grad_selection hp hjp
  have hg : (grad p 0 (j+1) (psi p j)) ^ 2 = (2 * tS p (j+1) * alph p j ^ 2) ^ 2 := by
    rw [← sq_abs, h1]
  rw [hg]
  have ha := alph_sq_ge hp j
  have ht := tS_pos hp (by omega : 1 ≤ j+1) (by omega : j+1 ≤ p)
  have hsum : ∑ l ∈ Icc (j+1) p, tS p l ^ 2 ≤ (p:ℝ) * tS p (j+1) ^ 2 := by
    calc ∑ l ∈ Icc (j+1) p, tS p l ^ 2 ≤ ∑ l ∈ Icc (j+1) p, tS p (j+1) ^ 2 := by
          apply Finset.sum_le_sum
          intro l hl
          simp at hl
          have hl0 := tS_pos hp (by omega : 1 ≤ l) hl.2
          have : tS p l ≤ tS p (j+1) := by
            rcases Nat.eq_or_lt_of_le hl.1 with h | h
            · rw [← h]
            · exact (tS_strictAnti hp (by omega) h).le
          nlinarith
      _ = ((Icc (j+1) p).card : ℝ) * tS p (j+1) ^ 2 := by simp
      _ ≤ (p:ℝ) * tS p (j+1) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Icc (j+1) p).card ≤ p := by simp
          exact_mod_cast this
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : 4 * (1 / (2 * (p:ℝ))) * (alph p j ^ 2 * ∑ l ∈ Icc (j+1) p, tS p l ^ 2)
      ≤ 4 * (1 / (2 * (p:ℝ))) * (alph p j ^ 2 * ((p:ℝ) * tS p (j+1) ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine h2.trans ?_
  have : 4 * (1 / (2 * (p:ℝ))) * (alph p j ^ 2 * ((p:ℝ) * tS p (j+1) ^ 2)) = 2 * alph p j ^ 2 * tS p (j+1) ^ 2 := by
    field_simp; ring
  rw [this]
  nlinarith [sq_nonneg (tS p (j+1)), mul_nonneg (sq_nonneg (tS p (j+1))) (sq_nonneg (alph p j)),
    mul_nonneg (sq_nonneg (tS p (j+1))) (by linarith : 0 ≤ alph p j ^ 2 - 1/2),
    mul_nonneg (mul_nonneg (sq_nonneg (tS p (j+1))) (sq_nonneg (alph p j))) (by linarith : 0 ≤ alph p j ^ 2 - 1/2)]

lemma alph_zero {p : ℕ} (_hp : 1 ≤ p) : alph p 0 = 1 := by
  unfold alph; simp

lemma psi_zero_eq_e0 {p : ℕ} (hp : 1 ≤ p) : psi p 0 = e0 := by
  funext m
  by_cases h : m = 0
  · subst h; rw [psi_zero, alph_zero hp]; simp [e0]
  · rw [psi_big (by omega)]; simp [e0, h]

/-- `E_init = <z_0|H|z_0> = 0` -/
lemma energy_e0 (p : ℕ) : energy p e0 = 0 := by
  have : ∀ m, e0 m * Hop p e0 m = 0 := by
    intro m
    by_cases h : m = 0
    · subst h; simp [e0, Hop]
    · simp [e0, h]
  unfold energy ip; simp [this]

/-- `‖A_{ik}‖ = 1` on the sector: `‖A v‖² = v_i² + v_k² ≤ ‖v‖²`, with equality at `v = z_i`. -/
theorem norm_Aop {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) :
    (∀ v, ip p (Aop i k v) (Aop i k v) = v i ^ 2 + v k ^ 2 ∧ ip p (Aop i k v) (Aop i k v) ≤ ip p v v) ∧
    ∃ v, ip p v v = 1 ∧ ip p (Aop i k v) (Aop i k v) = 1 := by
  have key : ∀ v : ℕ → ℝ, ip p (Aop i k v) (Aop i k v) = v i ^ 2 + v k ^ 2 := by
    intro v
    rw [ip_Aop hik hi hk]
    simp [Aop, hik]; ring
  refine ⟨fun v => ⟨key v, ?_⟩, fun m => if m = i then 1 else 0, ?_, ?_⟩
  · rw [key]
    unfold ip
    have hsub : ({i, k} : Finset ℕ) ⊆ range (p+1) := by
      intro m hm; simp at hm; simp; rcases hm with rfl | rfl <;> omega
    calc v i ^ 2 + v k ^ 2 = ∑ m ∈ ({i, k} : Finset ℕ), v m * v m := by
          rw [Finset.sum_pair hik]; ring
      _ ≤ ∑ m ∈ range (p+1), v m * v m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => mul_self_nonneg _)
  · unfold ip
    simp [Finset.sum_ite_eq', Finset.mem_range]; omega
  · rw [key]; simp [Ne.symm hik]


/-! ### Circuits, reachable set, global reoptimization -/

/-- the ADAPT circuit `e^{θ_{n} A_{n}} ⋯ e^{θ_1 A_1}|z_0⟩` for generators `gens 0, gens 1, …`
(`gens n` is the generator appended at depth `n+1`) and angles `θ n`. -/
noncomputable def circ (gens : ℕ → ℕ × ℕ) (θ : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => e0
  | n+1 => rot (gens n).1 (gens n).2 (θ n) (circ gens θ n)

/-- states reachable at depth `j` by varying **all** angles -/
def Reach (gens : ℕ → ℕ × ℕ) (j : ℕ) : Set (ℕ → ℝ) := {v | ∃ θ, v = circ gens θ j}

lemma circ_congr (gens : ℕ → ℕ × ℕ) {θ θ' : ℕ → ℝ} (j : ℕ) (h : ∀ n < j, θ n = θ' n) :
    circ gens θ j = circ gens θ' j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    simp only [circ]
    rw [ih (fun m hm => h m (by omega)), h n (by omega)]

lemma rot_mem_reach {gens : ℕ → ℕ × ℕ} {j : ℕ} {u : ℕ → ℝ} (hu : u ∈ Reach gens j) (φ : ℝ) :
    rot (gens j).1 (gens j).2 φ u ∈ Reach gens (j+1) := by
  obtain ⟨θ, rfl⟩ := hu
  refine ⟨fun n => if n = j then φ else θ n, ?_⟩
  simp only [circ, ite_true]
  have := circ_congr gens (θ := fun n => if n = j then φ else θ n) (θ' := θ) j
    (by intro n hn; simp [Nat.ne_of_lt hn])
  rw [this]

lemma sum_split2 {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) (g : ℕ → ℝ) :
    ∑ m ∈ range (p+1), g m = g i + g k + ∑ m ∈ ((range (p+1)).erase i).erase k, g m := by
  rw [← Finset.add_sum_erase (range (p+1)) g (show i ∈ range (p+1) by simp; omega),
    ← Finset.add_sum_erase ((range (p+1)).erase i) g (show k ∈ (range (p+1)).erase i by simp [Ne.symm hik]; omega)]
  ring

lemma ip_rot {p i k : ℕ} (hik : i ≠ k) (hi : i ≤ p) (hk : k ≤ p) (θ : ℝ) (v : ℕ → ℝ) :
    ip p (rot i k θ v) (rot i k θ v) = ip p v v := by
  unfold ip
  rw [sum_split2 hik hi hk, sum_split2 hik hi hk (fun m => v m * v m)]
  have hrest : ∑ m ∈ ((range (p+1)).erase i).erase k, rot i k θ v m * rot i k θ v m =
      ∑ m ∈ ((range (p+1)).erase i).erase k, v m * v m := by
    apply Finset.sum_congr rfl
    intro m hm
    simp at hm
    simp [rot, hm.1, hm.2.1]
  rw [hrest]
  have h1 : rot i k θ v i = Real.cos θ * v i - Real.sin θ * v k := by simp [rot]
  have h2 : rot i k θ v k = Real.sin θ * v i + Real.cos θ * v k := by simp [rot, Ne.symm hik]
  rw [h1, h2]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [this]

lemma polar_exists (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = a ^ 2 + b ^ 2 ∧ ρ * Real.cos θ = a ∧ ρ * Real.sin θ = b := by
  refine ⟨‖(⟨a, b⟩ : ℂ)‖, Complex.arg ⟨a, b⟩, norm_nonneg _, ?_, Complex.norm_mul_cos_arg _,
    Complex.norm_mul_sin_arg _⟩
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- With hub–leaf generators `A_{0,1},…,A_{0,j}` the reachable set is exactly the set of unit real
vectors on `z_0..z_j` (for `j = 0` just `z_0`; the sign of `z_0` is only reachable for `j ≥ 1`). -/
theorem reach_iff {p : ℕ} {gens : ℕ → ℕ × ℕ} (j : ℕ) (hj : j ≤ p) (hg : ∀ n < j, gens n = (0, n+1))
    (v : ℕ → ℝ) :
    v ∈ Reach gens j ↔ (∀ m, j < m → v m = 0) ∧ ip p v v = 1 ∧ (j = 0 → 0 ≤ v 0) := by
  induction j generalizing v with
  | zero =>
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨fun m hm => by simp [circ, e0, Nat.pos_iff_ne_zero.mp hm], ?_, fun _ => by simp [circ, e0]⟩
      unfold ip
      simp [circ, e0, Finset.sum_ite_eq']
    · rintro ⟨hs, hn, h0⟩
      refine ⟨fun _ => 0, ?_⟩
      funext m
      by_cases hm : m = 0
      · subst hm
        have : ip p v v = v 0 * v 0 := by
          unfold ip
          have hz : ∑ i ∈ Icc 1 p, v i * v i = 0 :=
            Finset.sum_eq_zero (fun i hi => by simp at hi; rw [hs i (by omega)]; ring)
          rw [sum_range_split, hz]; ring
        have h1 : v 0 * v 0 = 1 := by rw [← this]; exact hn
        have h2 := h0 rfl
        have : v 0 = 1 := by nlinarith
        simp [circ, e0, this]
      · simp [circ, e0, hm, hs m (by omega)]
  | succ j ih =>
    have hg' : ∀ n < j, gens n = (0, n+1) := fun n hn => hg n (by omega)
    have hgj : gens j = (0, j+1) := hg j (by omega)
    constructor
    · rintro ⟨θ, rfl⟩
      have hu : circ gens θ j ∈ Reach gens j := ⟨θ, rfl⟩
      obtain ⟨hs, hn, -⟩ := (ih (by omega) hg' _).mp hu
      have hc : circ gens θ (j+1) = rot 0 (j+1) (θ j) (circ gens θ j) := by
        simp only [circ]; rw [hgj]
      rw [hc]
      refine ⟨fun m hm => ?_, ?_, fun h => by omega⟩
      · simp [rot, show m ≠ 0 by omega, show m ≠ j+1 by omega, hs m (by omega)]
      · rw [ip_rot (by omega) (by omega) (by omega)]; exact hn
    · rintro ⟨hs, hn, -⟩
      obtain ⟨ρ, θ, hρ0, hρ, hc, hsn⟩ := polar_exists (v 0) (v (j+1))
      set u : ℕ → ℝ := fun m => if m = 0 then ρ else if m = j+1 then 0 else v m with hu
      have hu_mem : u ∈ Reach gens j := by
        rw [ih (by omega) hg']
        refine ⟨fun m hm => ?_, ?_, fun _ => by simp [hu, hρ0]⟩
        · simp only [hu]
          rw [ite_eq_right (by omega)]
          by_cases h : m = j+1
          · simp [h]
          · rw [ite_eq_right h]; exact hs m (by omega)
        · have e1 := sum_split2 (p := p) (i := 0) (k := j+1) (by omega) (by omega) (by omega) (fun m => u m * u m)
          have e2 := sum_split2 (p := p) (i := 0) (k := j+1) (by omega) (by omega) (by omega) (fun m => v m * v m)
          have e3 : ∑ m ∈ ((range (p+1)).erase 0).erase (j+1), u m * u m =
              ∑ m ∈ ((range (p+1)).erase 0).erase (j+1), v m * v m := by
            apply Finset.sum_congr rfl
            intro m hm
            simp at hm
            simp [hu, hm.1, hm.2.1]
          unfold ip at hn ⊢
          have e4 : u 0 = ρ := by simp [hu]
          have e5 : u (j+1) = 0 := by simp [hu]
          rw [e1, e3, e4, e5]
          rw [e2] at hn
          nlinarith [hn]
      have hr : rot 0 (j+1) θ u ∈ Reach gens (j+1) := by
        have := rot_mem_reach hu_mem θ
        rw [hgj] at this; exact this
      have hv : v = rot 0 (j+1) θ u := by
        funext m
        simp only [rot]
        by_cases h0 : m = 0
        · subst h0; simp [hu]; linarith [hc, mul_comm ρ (Real.cos θ)]
        · by_cases h1 : m = j+1
          · subst h1; simp [hu]; linarith [hsn, mul_comm ρ (Real.sin θ)]
          · simp [hu, h0, h1]
      rw [hv]; exact hr


/-- Exact global reoptimization at depth `j`: `v` is reachable and has energy at most that of every
reachable state (all angles of the circuit are free). -/
def IsGlobalOpt (p : ℕ) (gens : ℕ → ℕ × ℕ) (j : ℕ) (v : ℕ → ℝ) : Prop :=
  v ∈ Reach gens j ∧ ∀ w ∈ Reach gens j, energy p v ≤ energy p w

/-- For `1 ≤ j ≤ p` with hub–leaf generators, the exact global reoptimization at depth `j` is `±ψ_j`
(Eqn star-states): the optimum exists, is unique up to global sign, and has energy `-x_j`. -/
theorem globalOpt_iff {p : ℕ} (hp : 1 ≤ p) {gens : ℕ → ℕ × ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p)
    (hg : ∀ n < j, gens n = (0, n+1)) (v : ℕ → ℝ) :
    IsGlobalOpt p gens j v ↔ (v = psi p j ∨ v = -psi p j) := by
  have hpsi_mem : psi p j ∈ Reach gens j := by
    rw [reach_iff (p := p) j hj hg]
    exact ⟨psi_support, ip_psi_self hp hj, fun h => by omega⟩
  have hneg_mem : -psi p j ∈ Reach gens j := by
    rw [reach_iff (p := p) j hj hg]
    refine ⟨fun m hm => by simp [psi_support m hm], ?_, fun h => by omega⟩
    have := ip_psi_self hp hj
    unfold ip at this ⊢
    simpa using this
  constructor
  · rintro ⟨hv, hmin⟩
    obtain ⟨hs, hn, -⟩ := (reach_iff (p := p) j hj hg v).mp hv
    have h1 := hmin _ hpsi_mem
    rw [energy_psi hp hj] at h1
    have h2 := block_ge hp hj v hs hn
    exact block_min_unique hp hj v hs hn (le_antisymm h1 h2)
  · intro h
    have hv : v ∈ Reach gens j := by rcases h with rfl | rfl <;> assumption
    refine ⟨hv, fun w hw => ?_⟩
    obtain ⟨hs, hn, -⟩ := (reach_iff (p := p) j hj hg w).mp hw
    have h2 := block_ge hp hj w hs hn
    have : energy p v = - xr p j := by
      rcases h with rfl | rfl
      · exact energy_psi hp hj
      · rw [energy_neg]; exact energy_psi hp hj
    linarith

/-- **ADAPT trajectory on the star family** (sector model). Hypotheses are Algorithm 2 with
global reoptimization assumed directly as `IsGlobalOpt` (the safeguard branch of Algorithm 2 is not
modeled for the star family): `s 0 = z_0`; the selected generator `sel j ∈ pool` maximizes `|⟨s_j|[H,A]|s_j⟩|`
over the pool `{A_{ik} : 0 ≤ i < k ≤ p}`; the state `s (j+1)` is an exact global minimizer of the energy
over all angles of the circuit built from `sel 0,…,sel j`.
Conclusion: `sel j = A_{0,j+1}` (leaves `1,2,…,p` in order) and `s j = ±ψ_j` for every `0 ≤ j ≤ p`. -/
theorem trajectory {p : ℕ} (hp : 1 ≤ p) (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ)
    (h0 : s 0 = e0)
    (hsel : ∀ j < p, (sel j).1 < (sel j).2 ∧ (sel j).2 ≤ p ∧
      ∀ i k, i < k → k ≤ p → |grad p i k (s j)| ≤ |grad p (sel j).1 (sel j).2 (s j)|)
    (hopt : ∀ j < p, IsGlobalOpt p sel (j+1) (s (j+1))) :
    ∀ j ≤ p, (s j = psi p j ∨ s j = -psi p j) ∧ ∀ n < j, sel n = (0, n+1) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨Or.inl (by rw [h0, psi_zero_eq_e0 hp]), fun n hn => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨hs, hsel0⟩ := ih (by omega)
    obtain ⟨hq1, hq2, hq3⟩ := hsel j (by omega)
    have hgrad : ∀ i k, i < k → k ≤ p → |grad p i k (s j)| = |grad p i k (psi p j)| := by
      intro i k hik hkp
      rcases hs with h | h
      · rw [h]
      · rw [h, grad_neg (by omega) (by omega) hkp]
    obtain ⟨hA, hB⟩ := grad_selection hp (show j < p by omega)
    have hselj : sel j = (0, j+1) := by
      by_contra hne
      have := hB (sel j).1 (sel j).2 hq1 hq2 (by simpa [Prod.ext_iff] using hne)
      have h3 := hq3 0 (j+1) (by omega) (by omega)
      rw [hgrad _ _ hq1 hq2] at h3
      rw [hgrad 0 (j+1) (by omega) (by omega), hA] at h3
      linarith
    have hg : ∀ n < j + 1, sel n = (0, n+1) := by
      intro n hn
      by_cases h : n < j
      · exact hsel0 n h
      · have : n = j := by omega
        subst this; exact hselj
    refine ⟨?_, hg⟩
    exact (globalOpt_iff hp (by omega) hj hg _).mp (hopt j (by omega))

/-- `ψ_p = g` in the one-excitation sector: `ψ_p` has the minimal Rayleigh energy `-x_p` over all unit
vectors of the sector and is the unique minimizer up to sign. -/
theorem psi_p_is_ground {p : ℕ} (hp : 1 ≤ p) :
    energy p (psi p p) = - xr p p ∧ ip p (psi p p) (psi p p) = 1 ∧
    (∀ w : ℕ → ℝ, (∀ m, p < m → w m = 0) → ip p w w = 1 → - xr p p ≤ energy p w) ∧
    (∀ w : ℕ → ℝ, (∀ m, p < m → w m = 0) → ip p w w = 1 → energy p w = - xr p p →
      w = psi p p ∨ w = -psi p p) :=
  ⟨energy_psi hp le_rfl, ip_psi_self hp le_rfl, fun w hs hn => block_ge hp le_rfl w hs hn,
    fun w hs hn he => block_min_unique hp le_rfl w hs hn he⟩


/-- Non-vacuity: the hypotheses of `trajectory` are satisfied by `s j = ψ_j`, `sel j = A_{0,j+1}`. -/
theorem trajectory_hyps_satisfiable {p : ℕ} (hp : 1 ≤ p) :
    psi p 0 = e0 ∧
    (∀ j < p, ((0:ℕ), j+1).1 < ((0:ℕ), j+1).2 ∧ ((0:ℕ), j+1).2 ≤ p ∧
      ∀ i k, i < k → k ≤ p →
        |grad p i k (psi p j)| ≤ |grad p ((0:ℕ), j+1).1 ((0:ℕ), j+1).2 (psi p j)|) ∧
    (∀ j < p, IsGlobalOpt p (fun n => ((0:ℕ), n+1)) (j+1) (psi p (j+1))) := by
  refine ⟨psi_zero_eq_e0 hp, fun j hj => ⟨by simp, by simp; omega, fun i k hik hkp => ?_⟩, fun j hj => ?_⟩
  · obtain ⟨hA, hB⟩ := grad_selection hp hj
    by_cases h : (i, k) = (0, j+1)
    · simp only [Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact le_rfl
    · exact (hB i k hik hkp h).le.trans_eq hA.symm
  · exact (globalOpt_iff hp (by omega) (by omega) (fun n _ => rfl) _).mpr (Or.inl rfl)

end StarAdapt
end ASQCI
