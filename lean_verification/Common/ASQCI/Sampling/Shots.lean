import Mathlib

/-!
# Shot model and expected omitted weight

A raw shot model (`ShotModel`: each circuit returns an invalid bitstring `none` or a valid
configuration `some z`), the product probability on `N j` independent shots per circuit, and the
retained set `S0 ∪ {valid observed configurations}`.  Proves the retention probability
`Pr(z ∉ retained) = ∏_j (1 - q_j z)^{N_j}` for `z ∉ S0` (`prob_not_retained`), the expected omitted
ground-state weight `E[M] = M_pool` (eqn:pooled-omitted-weight, `expect_omitted`), its
single-circuit specialization, and monotonicity for any random set containing the retained set.
-/

namespace ASQCI.Shots
open Finset

variable {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]

/-- Raw shot model: circuit `j` returns `none` (invalid bitstring) or `some z` with prob `P j _`. -/
structure ShotModel (Z ι : Type*) where
  P : ι → Option Z → ℝ
  nonneg : ∀ j o, 0 ≤ P j o
  sum_one : ∀ [Fintype Z] j, ∑ o : Option Z, P j o = 1

/-- Outcome space: `N j` independent raw shots from each circuit `j`. -/
abbrev Omega (Z : Type*) (N : ι → ℕ) := (j : ι) → Fin (N j) → Option Z

/-- Product probability of an outcome. -/
def weight (M : ShotModel Z ι) (N : ι → ℕ) (ω : Omega Z N) : ℝ :=
  ∏ j, ∏ i : Fin (N j), M.P j (ω j i)

/-- Probability of observing valid `z` in one shot of circuit `j`. -/
def q (M : ShotModel Z ι) (j : ι) (z : Z) : ℝ := M.P j (some z)

/-- Expectation as an explicit finite sum. -/
def expect (M : ShotModel Z ι) (N : ι → ℕ) (X : Omega Z N → ℝ) : ℝ :=
  ∑ ω, weight M N ω * X ω

/-- Retained set: `S0` together with every valid observed configuration. -/
def retained (S0 : Finset Z) {N : ι → ℕ} (ω : Omega Z N) : Finset Z :=
  S0 ∪ univ.filter (fun z => ∃ j i, ω j i = some z)

/-- Omitted ground-state weight of a set `T`. -/
def omittedOf (mu : Z → ℝ) (T : Finset Z) : ℝ := ∑ z, if z ∈ T then 0 else mu z

omit [DecidableEq Z] in
lemma sum_prod_prod (N : ι → ℕ) (g : ι → Option Z → ℝ) :
    ∑ ω : Omega Z N, ∏ j, ∏ i : Fin (N j), g j (ω j i)
      = ∏ j, (∑ o : Option Z, g j o) ^ N j := by
  have h1 : ∀ j, ∑ a : Fin (N j) → Option Z, ∏ i, g j (a i) = (∑ o, g j o) ^ N j := by
    intro j
    have := Finset.prod_univ_sum (fun (_ : Fin (N j)) => (univ : Finset (Option Z)))
      (fun _ o => g j o)
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp
  have h2 := Finset.prod_univ_sum (fun (j : ι) => (univ : Finset (Fin (N j) → Option Z)))
    (fun j a => ∏ i, g j (a i))
  rw [Fintype.piFinset_univ] at h2
  rw [Finset.prod_congr rfl (fun j _ => h1 j)] at h2
  exact h2.symm

omit [DecidableEq Z] in
lemma expect_one (M : ShotModel Z ι) (N : ι → ℕ) : expect M N (fun _ => 1) = 1 := by
  unfold expect weight
  simp only [mul_one]
  rw [sum_prod_prod N M.P]
  simp [M.sum_one]

/-- Pr(z not retained) = ∏_j (1 - q_j z)^{N_j}, for `z ∉ S0`. -/
theorem prob_not_retained (M : ShotModel Z ι) (N : ι → ℕ) (S0 : Finset Z) {z : Z}
    (hz : z ∉ S0) :
    expect M N (fun ω => if z ∈ retained S0 ω then 0 else 1)
      = ∏ j, (1 - q M j z) ^ N j := by
  have ind : ∀ ω : Omega Z N, (if z ∈ retained S0 ω then (0:ℝ) else 1)
      = ∏ j, ∏ i : Fin (N j), (if some z = ω j i then (0:ℝ) else 1) := by
    intro ω
    by_cases h : ∃ j i, ω j i = some z
    · obtain ⟨j, i, hji⟩ := h
      have hz' : z ∈ retained S0 ω := by
        unfold retained; simp only [mem_union, mem_filter, mem_univ, true_and]
        exact Or.inr ⟨j, i, hji⟩
      rw [ite_eq_left hz']
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hji]
    · push Not at h
      have hz' : z ∉ retained S0 ω := by
        unfold retained; simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_exists]
        exact ⟨hz, h⟩
      rw [ite_eq_right hz']
      symm
      refine Finset.prod_eq_one (fun j _ => Finset.prod_eq_one (fun i _ => ?_))
      have := h j i
      simp [Ne.symm this]
  have key : ∀ ω : Omega Z N, weight M N ω * (if z ∈ retained S0 ω then 0 else 1)
      = ∏ j, ∏ i : Fin (N j), (M.P j (ω j i) * (if some z = ω j i then 0 else 1)) := by
    intro ω
    rw [ind ω]
    unfold weight
    simp only [← Finset.prod_mul_distrib]
  unfold expect
  simp_rw [key]
  rw [sum_prod_prod N (fun j o => M.P j o * (if some z = o then 0 else 1))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1
  have h1 := M.sum_one j
  rw [Fintype.sum_option] at h1 ⊢
  simp only [reduceCtorEq, ite_false, mul_one, mul_zero, Option.some.injEq, mul_ite]
  have e : ∀ x, (if z = x then (0:ℝ) else M.P j (some x))
      = M.P j (some x) - if z = x then M.P j (some x) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [mem_univ, ite_true, q]
  linarith


/-- Pooled omitted weight `M_pool` (paper eqn:pooled-omitted-weight). -/
def Mpool (M : ShotModel Z ι) (N : ι → ℕ) (S0 : Finset Z) (mu : Z → ℝ) : ℝ :=
  ∑ z ∈ S0ᶜ, mu z * ∏ j, (1 - q M j z) ^ N j

lemma omittedOf_eq (mu : Z → ℝ) (T : Finset Z) :
    omittedOf mu T = ∑ z, mu z * (if z ∈ T then 0 else 1) := by
  unfold omittedOf
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs <;> simp

omit [DecidableEq ι] in
lemma subset_retained (S0 : Finset Z) {N : ι → ℕ} (ω : Omega Z N) : S0 ⊆ retained S0 ω :=
  Finset.subset_union_left

/-- Expected omitted ground-state probability equals `M_pool`
(exact identity, independent raw shots). -/
theorem expect_omitted (M : ShotModel Z ι) (N : ι → ℕ) (S0 : Finset Z) (mu : Z → ℝ) :
    expect M N (fun ω => omittedOf mu (retained S0 ω)) = Mpool M N S0 mu := by
  unfold expect Mpool
  simp_rw [omittedOf_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_sum_compl S0]
  have h0 : ∑ z ∈ S0, ∑ ω : Omega Z N, weight M N ω * (mu z * (if z ∈ retained S0 ω then 0 else 1)) = 0 := by
    refine Finset.sum_eq_zero (fun z hz => Finset.sum_eq_zero (fun ω _ => ?_))
    simp [subset_retained S0 ω hz]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hz' : z ∉ S0 := by simpa using hz
  have := prob_not_retained M N S0 hz'
  unfold expect at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

/-- Single-circuit model: only circuit `j`, all shots drawn from it. -/
def ShotModel.single (M : ShotModel Z ι) (j : ι) : ShotModel Z Unit where
  P _ := M.P j
  nonneg _ := M.nonneg j
  sum_one _ := M.sum_one j

omit [Fintype ι] [DecidableEq ι] in
/-- Expected omitted probability for QSCI on `C_j` with `Ntot` shots: `M_j^single`. -/
theorem expect_omitted_single (M : ShotModel Z ι) (j : ι) (Ntot : ℕ) (S0 : Finset Z)
    (mu : Z → ℝ) :
    expect (M.single j) (fun _ : Unit => Ntot) (fun ω => omittedOf mu (retained S0 ω))
      = ∑ z ∈ S0ᶜ, mu z * (1 - q M j z) ^ Ntot := by
  rw [expect_omitted]
  unfold Mpool
  simp [q, ShotModel.single]

/-- Any random set containing the retained set omits no more weight, pointwise and in expectation
(`mu ≥ 0`). -/
theorem expect_omitted_mono (M : ShotModel Z ι) (N : ι → ℕ) (S0 : Finset Z) (mu : Z → ℝ)
    (hmu : ∀ z, 0 ≤ mu z) (T : Omega Z N → Finset Z)
    (hT : ∀ ω, retained S0 ω ⊆ T ω) :
    expect M N (fun ω => omittedOf mu (T ω)) ≤ Mpool M N S0 mu := by
  rw [← expect_omitted]
  unfold expect
  refine Finset.sum_le_sum (fun ω _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => Finset.prod_nonneg
    fun i _ => M.nonneg _ _)
  unfold omittedOf
  refine Finset.sum_le_sum (fun z _ => ?_)
  by_cases h : z ∈ T ω
  · simp [h, hmu z, apply_ite]
  · have : z ∉ retained S0 ω := fun hh => h (hT ω hh)
    simp [h, this]

end ASQCI.Shots
