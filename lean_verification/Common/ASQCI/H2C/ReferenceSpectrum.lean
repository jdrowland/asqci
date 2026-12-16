import ASQCI.H2C.Reference
import ASQCI.H2.GroupBounds

/-!
# H₂ chain: reference spectrum of `H0 h + c`

* `exists_setting_of_gap`: general lemma. A unit `v` with `qf H v = e` and
  `Δ(‖u‖² - |⟨v,u⟩|²) ≤ ⟨u,(H-e)u⟩ ≤ W‖u‖²` makes `H` the Hamiltonian of a `Setting` with
  `E0 = e`, `gap ≥ Δ`, `width ≤ W`, ground state `v` up to a phase.
* `tensor_union_bound`, `local_bounds`, `tensor_sum_bounds`: the quantum union bound
  `Σ_r (1 - P_r) ⪰ 1 - ∏ P_r` for commuting rank-one tensor-factor projectors, and the lift of a
  local gap/width bound to `Σ_r locX r h'` (proved via `A = Bᴴ B` factorisation, no fibres).
* `H0_bounds`, `exists_setting_H0`: apply this to `H0 h + c` on the sector `N_α = N_β = m`
  using `H2Chem.chempot` (the `ζ` terms cancel since `Σ_r (N_r - 2) = 0` on the sector).
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C


variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **General reference-spectrum lemma.**  If `v` is a unit vector with `qf H v = e`, and
`Dl (‖u‖² - |⟨v,u⟩|²) ≤ ⟨u,(H-e)u⟩ ≤ W ‖u‖²` for all `u`, then `H` is the Hamiltonian of a `Setting`
with ground energy `e`, gap `≥ Dl`, width `≤ W`, and ground state equal to `v` up to a phase. -/
theorem exists_setting_of_gap [Nontrivial Z] {H : Matrix Z Z ℂ} (hH : H.IsHermitian)
    {v : EuclideanSpace ℂ Z} (hv : ‖v‖ = 1) {e Dl W : ℝ} (hDl : 0 < Dl) (hve : qf H v = e)
    (hlow : ∀ u : EuclideanSpace ℂ Z, Dl * (‖u‖ ^ 2 - ‖inner ℂ v u‖ ^ 2) ≤ qf H u - e * ‖u‖ ^ 2)
    (hup : ∀ u : EuclideanSpace ℂ Z, qf H u - e * ‖u‖ ^ 2 ≤ W * ‖u‖ ^ 2) :
    ∃ P0 : Setting Z, P0.H = H ∧ P0.E0 = e ∧ Dl ≤ P0.gap ∧ P0.width ≤ W ∧
      ∀ z, ‖P0.g z‖ = ‖v z‖ := by
  set b := hH.eigenvectorBasis with hbdef
  set lam := hH.eigenvalues with hlamdef
  have hb : ∀ i, Matrix.toEuclideanLin H (b i) = (lam i : ℂ) • b i := by
    intro i
    have := hH.mulVec_eigenvectorBasis i
    ext z
    have h2 := congrFun this z
    simpa [hbdef, hlamdef, Matrix.toLpLin_apply, Complex.real_smul] using h2
  have hqb : ∀ i, qf H (b i) = lam i := by
    intro i
    unfold qf
    rw [hb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp [RCLike.re]
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hexp := qf_eq_expand hH b lam hb v
  have hpars : ∑ i, ‖inner ℂ (b i) v‖ ^ 2 = 1 := by rw [sum_sq_inner, hv]; norm_num
  have hge : ∀ i, e ≤ lam i := by
    intro i
    have := hlow (b i)
    rw [hqb i, hnb i] at this
    have h0 : 0 ≤ 1 - ‖inner ℂ v (b i)‖ ^ 2 := by
      have : ‖inner ℂ v (b i)‖ ≤ ‖v‖ * ‖b i‖ := norm_inner_le_norm _ _
      rw [hv, hnb i] at this
      nlinarith [norm_nonneg (inner ℂ v (b i))]
    nlinarith
  have hzero : ∀ i, (lam i - e) * ‖inner ℂ (b i) v‖ ^ 2 = 0 := by
    have hsum : ∑ i, (lam i - e) * ‖inner ℂ (b i) v‖ ^ 2 = 0 := by
      have : ∑ i, (lam i - e) * ‖inner ℂ (b i) v‖ ^ 2
          = ∑ i, lam i * ‖inner ℂ (b i) v‖ ^ 2 - e * ∑ i, ‖inner ℂ (b i) v‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← hexp, hpars, hve]; ring
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (hge j))
      (sq_nonneg _))).1 hsum i (Finset.mem_univ _)
  obtain ⟨i0, hi0⟩ : ∃ i0, ‖inner ℂ (b i0) v‖ ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hpars
  have hlam0 : lam i0 = e := by
    have := hzero i0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hi0
  have hc1 : ‖inner ℂ (b i0) v‖ ^ 2 = 1 := by
    have := hlow (b i0)
    rw [hqb i0, hnb i0, hlam0] at this
    have hs : ‖inner ℂ (b i0) v‖ ^ 2 ≤ 1 := by
      rw [← hpars]
      exact Finset.single_le_sum (f := fun i => ‖inner ℂ (b i) v‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i0)
    rw [norm_inner_symm] at this
    have : 0 ≤ Dl * (1 - ‖inner ℂ (b i0) v‖ ^ 2) := by nlinarith
    nlinarith
  have hothers : ∀ i, i ≠ i0 → ‖inner ℂ (b i) v‖ ^ 2 = 0 := by
    intro i hi
    have h1 : ‖inner ℂ (b i0) v‖ ^ 2 + ‖inner ℂ (b i) v‖ ^ 2 ≤ 1 := by
      rw [← hpars]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖inner ℂ (b i) v‖ ^ 2)
        (Finset.subset_univ {i0, i}) (fun j _ _ => sq_nonneg _)
      rw [Finset.sum_pair (Ne.symm hi)] at this
      exact this
    nlinarith [sq_nonneg ‖inner ℂ (b i) v‖]
  have hgapi : ∀ i, i ≠ i0 → e + Dl ≤ lam i := by
    intro i hi
    have := hlow (b i)
    rw [hqb i, hnb i, norm_inner_symm, hothers i hi] at this
    linarith
  let P0 : Setting Z := ⟨H, hH, i0, fun i hi => by
    show lam i0 < lam i
    have := hgapi i hi; rw [hlam0]; linarith⟩
  refine ⟨P0, rfl, ?_, ?_, ?_, ?_⟩
  · exact hlam0
  · have hE0 : P0.E0 = e := hlam0
    unfold Setting.gap
    rw [hE0]
    unfold Setting.E1
    have : e + Dl ≤ (Finset.univ.erase P0.i0).inf' (by
        obtain ⟨j, hj⟩ := exists_ne P0.i0
        exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩) P0.lam := by
      apply Finset.le_inf'
      intro i hi
      exact hgapi i (Finset.mem_erase.mp hi).1
    linarith
  · have hE0 : P0.E0 = e := hlam0
    unfold Setting.width
    rw [hE0]
    have : P0.Emax ≤ e + W := by
      apply Finset.sup'_le
      intro i _
      have := hup (b i)
      rw [hqb i, hnb i] at this
      show lam i ≤ e + W
      linarith
    linarith
  · intro z
    have hrep : v = inner ℂ (b i0) v • b i0 := by
      have h := b.sum_repr' v
      calc v = ∑ i, inner ℂ (b i) v • b i := h.symm
        _ = inner ℂ (b i0) v • b i0 := by
          rw [Finset.sum_eq_single i0]
          · intro i _ hi
            have : inner ℂ (b i) v = 0 := by
              have := hothers i hi
              exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
            rw [this, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hn : ‖inner ℂ (b i0) v‖ = 1 := by
      have := hc1
      nlinarith [norm_nonneg (inner ℂ (b i0) v)]
    have hz : v z = inner ℂ (b i0) v * b i0 z := by
      conv_lhs => rw [hrep]
      simp
    show ‖b i0 z‖ = ‖v z‖
    rw [hz, norm_mul, hn, one_mul]





/-! ### Abstract union bound for commuting orthogonal projections -/

section Union
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι : Type*}

omit [CompleteSpace V] in
private lemma proj_pythag (T : V →L[ℂ] V) (hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hid : T * T = T) (x : V) : ‖x‖ ^ 2 = ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 := by
  have hTT : ∀ x, T (T x) = T x := fun x => by
    have := congrArg (fun S : V →L[ℂ] V => S x) hid
    simpa using this
  have horth : inner ℂ (T x) (x - T x) = 0 := by
    have h1 := hsym x (T x)
    rw [hTT] at h1
    rw [inner_sub_right, h1, hsym x x, sub_self]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T x) (x - T x) horth
  rw [add_sub_cancel] at this
  simpa [sq] using this

omit [CompleteSpace V] in
private lemma proj_contract (T : V →L[ℂ] V) (hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hid : T * T = T) (x : V) : ‖T x‖ ≤ ‖x‖ := by
  have := proj_pythag T hsym hid x
  have h2 : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x - T x‖]
  exact le_of_sq_le_sq h2 (norm_nonneg _) |>.trans_eq rfl

/-- pairwise-commutation proof for `noncommProd` -/
theorem pw_of_comm {ι : Type*} {M : Type*} [Mul M] (P : ι → M) (hc : ∀ r s, Commute (P r) (P s))
    (s : Finset ι) : (↑s : Set ι).Pairwise (Function.onFun Commute P) := fun r _ t _ _ => hc r t

omit [CompleteSpace V] in
theorem union_bound [DecidableEq ι] (P : ι → V →L[ℂ] V)
    (hsym : ∀ r x y, inner ℂ (P r x) y = inner ℂ x (P r y))
    (hid : ∀ r, P r * P r = P r) (hc : ∀ r s, Commute (P r) (P s)) (s : Finset ι) (u : V) :
    ‖u‖ ^ 2 - ‖(s.noncommProd P (pw_of_comm P hc s)) u‖ ^ 2 ≤ ∑ r ∈ s, ‖u - P r u‖ ^ 2 := by
  have hcon : ∀ (s : Finset ι) (w : V),
      ‖(s.noncommProd P (pw_of_comm P hc s)) w‖ ≤ ‖w‖ := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro w; simp
    · intro a s ha ih w
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp]
      exact (proj_contract (P a) (hsym a) (hid a) _).trans (ih w)
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
    have hQc : Commute (P a) (s.noncommProd P (pw_of_comm P hc s)) :=
      Finset.noncommProd_commute _ _ _ _ (fun x _ => hc a x)
    have hpy := proj_pythag (P a) (hsym a) (hid a) ((s.noncommProd P (pw_of_comm P hc s)) u)
    have hcomm : P a ((s.noncommProd P (pw_of_comm P hc s)) u)
        = (s.noncommProd P (pw_of_comm P hc s)) (P a u) := by
      have := congrArg (fun S : V →L[ℂ] V => S u) hQc.eq
      simpa using this
    have h3 : ‖(s.noncommProd P (pw_of_comm P hc s)) u
          - P a ((s.noncommProd P (pw_of_comm P hc s)) u)‖ ≤ ‖u - P a u‖ := by
      have : (s.noncommProd P (pw_of_comm P hc s)) u
          - P a ((s.noncommProd P (pw_of_comm P hc s)) u)
          = (s.noncommProd P (pw_of_comm P hc s)) (u - P a u) := by rw [hcomm, map_sub]
      rw [this]; exact hcon s _
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_apply_eq_comp]
    linarith

end Union

/-! ### Operators on a tensor factor -/


section Loc
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

/-- `M` acting on tensor factor `r` of the product space `R → Y` -/
def locX (r : R) (M : Matrix Y Y ℂ) : Matrix (R → Y) (R → Y) ℂ :=
  fun y x => if ∀ r', r' ≠ r → y r' = x r' then M (y r) (x r) else 0

lemma sum_agree {α : Type*} [AddCommMonoid α] (x : R → Y) (r : R) (f : (R → Y) → α) :
    ∑ y, (if ∀ r', r' ≠ r → x r' = y r' then f y else 0) = ∑ o : Y, f (Function.update x r o) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y r) (fun o => Function.update x r o) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro b _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro r' hr'; simp [Function.update_of_ne hr']
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    funext r'
    by_cases hr : r' = r
    · subst hr; simp
    · simp [Function.update_of_ne hr, ha r' hr]
  · intro b _; simp
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    congr 1
    funext r'
    by_cases hr : r' = r
    · subst hr; simp
    · simp [Function.update_of_ne hr, ha r' hr]

lemma locX_mulVec (r : R) (M : Matrix Y Y ℂ) (w : (R → Y) → ℂ) (y : R → Y) :
    (locX r M *ᵥ w) y = ∑ o : Y, M (y r) o * w (Function.update y r o) := by
  simp only [Matrix.mulVec, dotProduct, locX, ite_mul, zero_mul]
  refine (sum_agree y r (fun x => M (y r) (x r) * w x)).trans ?_
  simp

lemma locX_mul (r : R) (M N : Matrix Y Y ℂ) : locX r M * locX r N = locX r (M * N) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro w
  funext y
  simp only [Matrix.toLin'_apply']
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  simp only [Matrix.mulVecLin_apply, locX_mulVec]
  simp only [Function.update_idem, Function.update_self, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype Y] in
lemma locX_conjTranspose (r : R) (M : Matrix Y Y ℂ) : (locX r M)ᴴ = locX r Mᴴ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, locX]
  by_cases hc : ∀ r', r' ≠ r → y r' = x r'
  · have hc' : ∀ r', r' ≠ r → x r' = y r' := fun r' h => (hc r' h).symm
    rw [ite_eq_left hc', ite_eq_left hc]
  · have hc' : ¬ ∀ r', r' ≠ r → x r' = y r' := fun H => hc fun r' h => (H r' h).symm
    rw [ite_eq_right hc', ite_eq_right hc]
    simp

omit [Fintype Y] in
lemma locX_add (r : R) (M N : Matrix Y Y ℂ) : locX r (M + N) = locX r M + locX r N := by
  ext y x; simp only [locX, Matrix.add_apply]; split_ifs <;> simp

omit [Fintype Y] in
lemma locX_sub (r : R) (M N : Matrix Y Y ℂ) : locX r (M - N) = locX r M - locX r N := by
  ext y x; simp only [locX, Matrix.sub_apply]; split_ifs <;> simp

omit [Fintype Y] in
lemma locX_smul (r : R) (c : ℂ) (M : Matrix Y Y ℂ) : locX r (c • M) = c • locX r M := by
  ext y x; simp only [locX, Matrix.smul_apply]; split_ifs <;> simp

omit [Fintype Y] in
lemma locX_one (r : R) : locX r (1 : Matrix Y Y ℂ) = 1 := by
  ext y x
  simp only [locX, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · by_cases hc : ∀ r', r' ≠ r → y r' = x r'
    · have : y r ≠ x r := by
        intro hyr; apply h; funext r'
        by_cases hr : r' = r
        · subst hr; exact hyr
        · exact hc r' hr
      simp [h, this]
    · simp [hc, h]

lemma locX_comm {r s : R} (hrs : r ≠ s) (M N : Matrix Y Y ℂ) :
    Commute (locX r M) (locX s N) := by
  show locX r M * locX s N = locX s N * locX r M
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro w
  funext y
  simp only [Matrix.toLin'_apply']
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [Matrix.mulVecLin_apply, locX_mulVec]
  have e1 : ∀ o : Y, Function.update y r o s = y s := fun o => Function.update_of_ne hrs.symm _ _
  have e2 : ∀ o : Y, Function.update y s o r = y r := fun o => Function.update_of_ne hrs _ _
  simp only [e1, e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm hrs]
  ring

end Loc

/-! ### Tensor-factor projectors -/


section Tensor
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

/-- rank-one projector `|η⟩⟨η|` on the local space -/
noncomputable def projM (η : EuclideanSpace ℂ Y) : Matrix Y Y ℂ :=
  Matrix.vecMulVec η.ofLp (star η.ofLp)

omit [Fintype Y] [DecidableEq Y] in
lemma projM_apply (η : EuclideanSpace ℂ Y) (y x : Y) : projM η y x = η y * star (η x) := rfl

omit [DecidableEq Y] in
lemma sum_mul_star_self (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) :
    ∑ k, η k * star (η k) = 1 := by
  have h : ‖η‖ ^ 2 = ∑ k, ‖η k‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [hη] at h
  have : ∀ k, η k * star (η k) = ((‖η k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [show star (η k) = starRingEnd ℂ (η k) from rfl, Complex.mul_conj']; push_cast; rfl
  simp only [this]
  rw [← Complex.ofReal_sum, ← h]; simp

omit [Fintype Y] [DecidableEq Y] in
lemma projM_conjTranspose (η : EuclideanSpace ℂ Y) : (projM η)ᴴ = projM η := by
  ext y x
  simp [Matrix.conjTranspose_apply, projM_apply, mul_comm]

omit [DecidableEq Y] in
lemma projM_mul (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) : projM η * projM η = projM η := by
  ext y x
  simp only [Matrix.mul_apply, projM_apply]
  have : ∀ k, η y * star (η k) * (η k * star (η x)) = (η y * star (η x)) * (η k * star (η k)) :=
    fun k => by ring
  simp only [this, ← Finset.mul_sum, sum_mul_star_self η hη, mul_one]

/-- the tensor-factor projector `P_r = |η⟩⟨η|` acting on factor `r` -/
noncomputable def PX (η : EuclideanSpace ℂ Y) (r : R) : EuclideanSpace ℂ (R → Y) →L[ℂ] EuclideanSpace ℂ (R → Y) :=
  Matrix.toEuclideanCLM (n := R → Y) (𝕜 := ℂ) (locX r (projM η))

lemma PX_apply (η : EuclideanSpace ℂ Y) (r : R) (w : EuclideanSpace ℂ (R → Y)) (y : R → Y) :
    (PX η r w) y = η (y r) * ∑ o, star (η o) * w (Function.update y r o) := by
  unfold PX
  have : (Matrix.toEuclideanCLM (n := R → Y) (𝕜 := ℂ) (locX r (projM η)) w) y
      = (locX r (projM η) *ᵥ w.ofLp) y := rfl
  rw [this, locX_mulVec]
  simp only [projM_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  show η (y r) * star (η o) * w (Function.update y r o) = _
  ring

lemma PX_sym (η : EuclideanSpace ℂ Y) (r : R) (x y : EuclideanSpace ℂ (R → Y)) :
    inner ℂ (PX η r x) y = inner ℂ x (PX η r y) := by
  have h : star (PX η r) = PX η r := by
    unfold PX
    rw [← map_star, Matrix.star_eq_conjTranspose, locX_conjTranspose, projM_conjTranspose]
  have := ContinuousLinearMap.adjoint_inner_right (PX η r) x y
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [h] at this
  exact this.symm

lemma PX_id (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) (r : R) : PX η r * PX η r = PX η r := by
  unfold PX
  rw [← map_mul, locX_mul, projM_mul η hη]

lemma PX_comm (η : EuclideanSpace ℂ Y) (r s : R) : Commute (PX η r) (PX η s) := by
  by_cases h : r = s
  · subst h; exact Commute.refl _
  · exact (locX_comm h _ _).map (Matrix.toEuclideanCLM (n := R → Y) (𝕜 := ℂ))

end Tensor

/-! ### Products of tensor-factor projectors -/


section Tensor2
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

/-- explicit form of `∏_{r ∈ s} P_r` -/
noncomputable def Qfun (η : EuclideanSpace ℂ Y) (s : Finset R) (w : (R → Y) → ℂ) : (R → Y) → ℂ :=
  fun x => (∏ r ∈ s, η (x r)) *
    ∑ c : R → Y, (if ∀ r, r ∉ s → x r = c r then (∏ r ∈ s, star (η (c r))) * w c else 0)

lemma Qfun_empty (η : EuclideanSpace ℂ Y) (w : (R → Y) → ℂ) : Qfun η ∅ w = w := by
  funext x
  simp only [Qfun, Finset.prod_empty, one_mul, Finset.notMem_empty, not_false_eq_true,
    forall_const]
  have : ∀ c : R → Y, (∀ r, x r = c r) ↔ x = c := fun c => (funext_iff).symm
  simp only [this]
  simp

lemma Qfun_step (η : EuclideanSpace ℂ Y) (s : Finset R) (a : R) (ha : a ∉ s)
    (w : (R → Y) → ℂ) (y : R → Y) :
    η (y a) * ∑ o, star (η o) * Qfun η s w (Function.update y a o) = Qfun η (insert a s) w y := by
  have hprod : ∀ o : Y, ∏ r ∈ s, η (Function.update y a o r) = ∏ r ∈ s, η (y r) := fun o =>
    Finset.prod_congr rfl fun r hr => by
      rw [Function.update_of_ne (by rintro rfl; exact ha hr)]
  have hcond : ∀ (o : Y) (c : R → Y),
      (∀ r, r ∉ s → Function.update y a o r = c r) ↔ (o = c a ∧ ∀ r, r ∉ insert a s → y r = c r) := by
    intro o c
    constructor
    · intro h
      refine ⟨by simpa using h a ha, fun r hr => ?_⟩
      have hra : r ≠ a := fun e => hr (e ▸ Finset.mem_insert_self _ _)
      have := h r (fun hs => hr (Finset.mem_insert_of_mem hs))
      rwa [Function.update_of_ne hra] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hra : r = a
      · subst hra; simpa using h1
      · rw [Function.update_of_ne hra]
        exact h2 r (by simp [hra, hr])
  simp only [Qfun, hprod]
  simp only [hcond, ite_and]
  rw [Finset.prod_insert ha]
  have hpc : ∀ c : R → Y, ∏ r ∈ insert a s, star (η (c r)) = star (η (c a)) * ∏ r ∈ s, star (η (c r)) :=
    fun c => Finset.prod_insert ha
  simp only [hpc]
  -- distribute
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ r, r ∉ insert a s → y r = c r
  · simp only [ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  · simp only [ite_eq_right hc, mul_zero, ite_self, Finset.sum_const_zero]



lemma noncomm_formula (η : EuclideanSpace ℂ Y) (s : Finset R) (w : EuclideanSpace ℂ (R → Y)) :
    (s.noncommProd (PX η) (pw_of_comm _ (PX_comm η) s)) w
      = WithLp.toLp 2 (Qfun η s w.ofLp) := by
  revert w
  refine Finset.induction_on s ?_ ?_
  · intro w
    simp [Qfun_empty]
  · intro a s ha ih w
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih w]
    ext y
    rw [PX_apply]
    exact Qfun_step η s a ha w.ofLp y

/-- the product vector `⊗_r η` -/
noncomputable def Vt (η : EuclideanSpace ℂ Y) : EuclideanSpace ℂ (R → Y) :=
  WithLp.toLp 2 (fun x => ∏ r, η (x r))

omit [DecidableEq Y] in
lemma norm_Vt (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) : ‖(Vt η : EuclideanSpace ℂ (R → Y))‖ = 1 := by
  have h : ‖(Vt η : EuclideanSpace ℂ (R → Y))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ x : R → Y, ‖(Vt η : EuclideanSpace ℂ (R → Y)) x‖ ^ 2 = ∏ r, ‖η (x r)‖ ^ 2 := by
      intro x
      simp only [Vt, norm_prod, Finset.prod_pow]
    simp only [h1]
    rw [← Fintype.prod_sum (fun (r : R) (o : Y) => ‖η o‖ ^ 2)]
    have h2 : ∑ o, ‖η o‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq η
      rw [hη] at this; simpa using this.symm
    simp [h2]
  have := norm_nonneg (Vt η : EuclideanSpace ℂ (R → Y))
  nlinarith

lemma Q_univ_eq (η : EuclideanSpace ℂ Y) (w : EuclideanSpace ℂ (R → Y)) :
    ((Finset.univ : Finset R).noncommProd (PX (R := R) η) (pw_of_comm _ (PX_comm η) Finset.univ)) w
      = inner ℂ (Vt η : EuclideanSpace ℂ (R → Y)) w • (Vt η : EuclideanSpace ℂ (R → Y)) := by
  rw [noncomm_formula]
  ext x
  simp only [Qfun, Finset.mem_univ, not_true_eq_false, false_implies]
  simp only [Vt, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [implies_true, ite_true]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [RCLike.inner_apply, map_prod, mul_comm]


theorem tensor_union_bound (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) (w : EuclideanSpace ℂ (R → Y)) :
    ‖w‖ ^ 2 - ‖inner ℂ (Vt η : EuclideanSpace ℂ (R → Y)) w‖ ^ 2
      ≤ ∑ r : R, ‖w - PX η r w‖ ^ 2 := by
  have hub := union_bound (PX (R := R) η) (fun r x y => PX_sym η r x y) (fun r => PX_id η hη r)
    (PX_comm η) Finset.univ w
  rw [Q_univ_eq, norm_smul, mul_pow, norm_Vt η hη] at hub
  simpa using hub

end Tensor2

/-! ### Quadratic forms -/


section QF
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma qf_add (M N : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) : qf (M + N) v = qf M v + qf N v := by
  unfold qf; rw [map_add, LinearMap.add_apply, inner_add_right, map_add]

lemma qf_sub (M N : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) : qf (M - N) v = qf M v - qf N v := by
  unfold qf; rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]

lemma qf_smul_real (c : ℝ) (M : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) :
    qf ((c : ℂ) • M) v = c * qf M v := by
  unfold qf
  rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  simp [RCLike.re]

lemma qf_one (v : EuclideanSpace ℂ Z) : qf (1 : Matrix Z Z ℂ) v = ‖v‖ ^ 2 := by
  unfold qf
  rw [Matrix.toLpLin_one]
  show RCLike.re (inner ℂ v v) = _
  rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast

lemma qf_conjTranspose_mul_self (B : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) :
    qf (Bᴴ * B) v = ‖Matrix.toEuclideanCLM (n := Z) (𝕜 := ℂ) B v‖ ^ 2 := by
  unfold qf
  have h1 : Matrix.toEuclideanLin (Bᴴ * B) v
      = Matrix.toEuclideanCLM (n := Z) (𝕜 := ℂ) (Bᴴ * B) v := rfl
  rw [h1, map_mul, ← Matrix.star_eq_conjTranspose, map_star, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
  norm_cast

/-- Hermitian + real quadratic form `≥ 0` gives `PosSemidef` -/
lemma posSemidef_of_qf {A : Matrix Z Z ℂ} (hA : A.IsHermitian) (hq : ∀ v, 0 ≤ qf A v) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  have hre := hq (WithLp.toLp 2 x)
  have hz : star x ⬝ᵥ (A *ᵥ x) = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ Z)
      (Matrix.toEuclideanLin A (WithLp.toLp 2 x)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hz]
  -- the value is real
  have him : (inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ Z)
      (Matrix.toEuclideanLin A (WithLp.toLp 2 x))).im = 0 := by
    have hsym : (Matrix.toEuclideanLin A).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have := hsym.im_inner_self_apply (WithLp.toLp 2 x : EuclideanSpace ℂ Z) |> fun h => h
    simpa using this
  rw [Complex.nonneg_iff]
  exact ⟨by simpa [qf] using hre, him.symm⟩

end QF

/-! ### Local bounds -/


section LocalBounds
open scoped MatrixOrder

lemma psd_factor {Y : Type*} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix Y Y ℂ, A = Bᴴ * B := by
  have h0 : 0 ≤ A := hA.nonneg
  refine ⟨CFC.sqrt A, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose, hs.star_eq, CFC.sqrt_mul_sqrt_self A h0]

end LocalBounds

section Tensor3
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

lemma qf_locX_nonneg {A : Matrix Y Y ℂ} (hA : A.PosSemidef) (r : R) (w : EuclideanSpace ℂ (R → Y)) :
    0 ≤ qf (locX r A) w := by
  obtain ⟨B, rfl⟩ := psd_factor A hA
  rw [← locX_mul, ← locX_conjTranspose, qf_conjTranspose_mul_self]
  positivity

lemma qf_projM (η : EuclideanSpace ℂ Y) (_hη : ‖η‖ = 1) (v : EuclideanSpace ℂ Y) :
    qf (projM η) v = ‖inner ℂ η v‖ ^ 2 := by
  have h : Matrix.toEuclideanLin (projM η) v = inner ℂ η v • η := by
    ext y
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, projM_apply]
    simp [PiLp.inner_apply, mul_comm, mul_left_comm]
    exact (Finset.mul_sum _ _ _).symm
  unfold qf
  rw [h, inner_smul_right]
  rw [← inner_conj_symm v η, RCLike.re_to_complex, Complex.mul_conj']
  norm_cast

lemma qf_PX (η : EuclideanSpace ℂ Y) (hη : ‖η‖ = 1) (r : R) (w : EuclideanSpace ℂ (R → Y)) :
    qf (locX r (projM η)) w = ‖PX η r w‖ ^ 2 := by
  unfold qf
  have h1 : Matrix.toEuclideanLin (locX r (projM η)) w = PX η r w := rfl
  rw [h1]
  have h2 : PX η r w = PX η r (PX η r w) := by
    have := congrArg (fun S => S w) (PX_id η hη r)
    simpa using this.symm
  conv_lhs => rw [h2]
  rw [← PX_sym, inner_self_eq_norm_sq_to_K]
  simp [RCLike.re_to_complex]
  norm_cast

end Tensor3

/-! ### Local bounds on tensor factors -/


section Tensor4
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
lemma herm_comb {h' : Matrix Y Y ℂ} (hh : h'.IsHermitian) (a b : ℝ) {P : Matrix Y Y ℂ}
    (hP : P.IsHermitian) :
    (h' - (a : ℂ) • (1 : Matrix Y Y ℂ) - (b : ℂ) • ((1 : Matrix Y Y ℂ) - P)).IsHermitian := by
  unfold Matrix.IsHermitian at *
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hh, hP]

omit [Fintype Y] in
lemma herm_comb2 {h' : Matrix Y Y ℂ} (hh : h'.IsHermitian) (a b : ℝ) :
    ((b : ℂ) • (1 : Matrix Y Y ℂ) - (h' - (a : ℂ) • (1 : Matrix Y Y ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian at *
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hh]

/-- local gap and width inequalities lift to each tensor factor -/
theorem local_bounds {h' : Matrix Y Y ℂ} (hh : h'.IsHermitian) {η : EuclideanSpace ℂ Y}
    (hη : ‖η‖ = 1) {e Dl W : ℝ}
    (hlow : ∀ v : EuclideanSpace ℂ Y, Dl * (‖v‖ ^ 2 - ‖inner ℂ η v‖ ^ 2) ≤ qf h' v - e * ‖v‖ ^ 2)
    (hup : ∀ v : EuclideanSpace ℂ Y, qf h' v - e * ‖v‖ ^ 2 ≤ W * ‖v‖ ^ 2)
    (r : R) (w : EuclideanSpace ℂ (R → Y)) :
    Dl * ‖w - PX η r w‖ ^ 2 ≤ qf (locX r h') w - e * ‖w‖ ^ 2 ∧
      qf (locX r h') w - e * ‖w‖ ^ 2 ≤ W * ‖w‖ ^ 2 := by
  constructor
  · have hP : (projM η).IsHermitian := projM_conjTranspose η
    have hpsd : (h' - (e : ℂ) • (1 : Matrix Y Y ℂ) - (Dl : ℂ) • ((1 : Matrix Y Y ℂ) - projM η)).PosSemidef := by
      refine posSemidef_of_qf (herm_comb hh e Dl hP) fun v => ?_
      rw [qf_sub, qf_sub, qf_smul_real, qf_smul_real, qf_sub, qf_one, qf_projM η hη]
      have := hlow v
      linarith
    have h0 := qf_locX_nonneg hpsd r w
    rw [locX_sub, locX_sub, locX_smul, locX_smul, locX_sub, locX_one, qf_sub, qf_sub,
      qf_smul_real, qf_smul_real, qf_sub, qf_one, qf_PX η hη] at h0
    have hpy := proj_pythag (PX η r) (PX_sym η r) (PX_id η hη r) w
    have h3 : ‖w‖ ^ 2 - ‖PX η r w‖ ^ 2 = ‖w - PX η r w‖ ^ 2 := by linarith
    rw [h3] at h0
    linarith
  · have hpsd : ((W : ℂ) • (1 : Matrix Y Y ℂ) - (h' - (e : ℂ) • (1 : Matrix Y Y ℂ))).PosSemidef := by
      refine posSemidef_of_qf (herm_comb2 hh e W) fun v => ?_
      rw [qf_sub, qf_sub, qf_smul_real, qf_smul_real, qf_one]
      have := hup v
      linarith
    have h0 := qf_locX_nonneg hpsd r w
    rw [locX_sub, locX_sub, locX_smul, locX_smul, locX_one, qf_sub, qf_sub,
      qf_smul_real, qf_smul_real, qf_one] at h0
    linarith

end Tensor4

/-! ### Bounds for sums of local terms -/


section Tensor5
variable {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

theorem tensor_sum_bounds {h' : Matrix Y Y ℂ} (hh : h'.IsHermitian) {η : EuclideanSpace ℂ Y}
    (hη : ‖η‖ = 1) {e Dl W : ℝ}
    (hlow : ∀ v : EuclideanSpace ℂ Y, Dl * (‖v‖ ^ 2 - ‖inner ℂ η v‖ ^ 2) ≤ qf h' v - e * ‖v‖ ^ 2)
    (hup : ∀ v : EuclideanSpace ℂ Y, qf h' v - e * ‖v‖ ^ 2 ≤ W * ‖v‖ ^ 2) (hDl : 0 ≤ Dl)
    (w : EuclideanSpace ℂ (R → Y)) :
    Dl * (‖w‖ ^ 2 - ‖inner ℂ (Vt η : EuclideanSpace ℂ (R → Y)) w‖ ^ 2)
        ≤ ∑ r : R, qf (locX r h') w - (Fintype.card R : ℝ) * e * ‖w‖ ^ 2 ∧
      ∑ r : R, qf (locX r h') w - (Fintype.card R : ℝ) * e * ‖w‖ ^ 2
        ≤ (Fintype.card R : ℝ) * W * ‖w‖ ^ 2 := by
  have hb := fun r => local_bounds hh hη hlow hup r w
  constructor
  · have h1 := tensor_union_bound η hη w
    have h2 : Dl * ∑ r : R, ‖w - PX η r w‖ ^ 2
        ≤ ∑ r : R, (qf (locX r h') w - e * ‖w‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => (hb r).1
    have h3 : ∑ r : R, (qf (locX r h') w - e * ‖w‖ ^ 2)
        = ∑ r : R, qf (locX r h') w - (Fintype.card R : ℝ) * e * ‖w‖ ^ 2 := by
      rw [Finset.sum_sub_distrib]; simp; ring
    nlinarith
  · have h2 : ∑ r : R, (qf (locX r h') w - e * ‖w‖ ^ 2) ≤ ∑ r : R, W * ‖w‖ ^ 2 :=
      Finset.sum_le_sum fun r _ => (hb r).2
    have h3 : ∑ r : R, (qf (locX r h') w - e * ‖w‖ ^ 2)
        = ∑ r : R, qf (locX r h') w - (Fintype.card R : ℝ) * e * ‖w‖ ^ 2 := by
      rw [Finset.sum_sub_distrib]; simp; ring
    simp at h2
    nlinarith

end Tensor5

/-! ### Embedding of the sector -/


section Bridge
variable {m : ℕ}

/-- embedding of the sector into the full product space `Fin m → (Orb → Bool)` -/
def ιc (x : Cfg m) : Fin m → (Orb → Bool) := fun r => locOcc x.1 r

lemma ιc_injective : Function.Injective (ιc (m := m)) :=
  fun x y h => eq_of_locOcc x y (fun r => congrFun h r)

/-- zero extension of a sector vector to the full product space -/
noncomputable def extv (u : EuclideanSpace ℂ (Cfg m)) : EuclideanSpace ℂ (Fin m → Orb → Bool) :=
  WithLp.toLp 2 (Function.extend ιc u.ofLp 0)

lemma extv_apply (u : EuclideanSpace ℂ (Cfg m)) (z : Cfg m) : extv u (ιc z) = u z := by
  show Function.extend ιc u.ofLp 0 (ιc z) = _
  exact ιc_injective.extend_apply _ _ _

lemma extv_apply_of_not (u : EuclideanSpace ℂ (Cfg m)) (x : Fin m → Orb → Bool)
    (hx : x ∉ Set.range (ιc (m := m))) : extv u x = 0 := by
  show Function.extend ιc u.ofLp 0 x = 0
  rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hx)]; rfl

lemma sum_ιc {α : Type*} [AddCommMonoid α] (f : Cfg m → α) (g : (Fin m → Orb → Bool) → α)
    (h' : ∀ x ∉ Set.range (ιc (m := m)), g x = 0) (h : ∀ z, f z = g (ιc z)) :
    ∑ z, f z = ∑ x, g x := Fintype.sum_of_injective ιc ιc_injective f g h' h

lemma inner_extv (u v : EuclideanSpace ℂ (Cfg m)) : inner ℂ (extv u) (extv v) = inner ℂ u v := by
  simp only [PiLp.inner_apply]
  symm
  refine sum_ιc _ _ (fun x hx => by simp [extv_apply_of_not _ x hx]) (fun z => by simp [extv_apply])

lemma norm_extv (u : EuclideanSpace ℂ (Cfg m)) : ‖extv u‖ = ‖u‖ := by
  have h := inner_extv u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖extv u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma locX_extv (r : Fin m) (M : Matrix (Orb → Bool) (Orb → Bool) ℂ) (u : EuclideanSpace ℂ (Cfg m))
    (z : Cfg m) :
    (Matrix.toEuclideanLin (locX r M) (extv u)) (ιc z) = (Matrix.toEuclideanLin (locM r M) u) z := by
  rw [toEuclideanLin_apply'', toEuclideanLin_apply'']
  simp only [Matrix.mulVec, dotProduct]
  symm
  refine sum_ιc _ _ (fun x hx => by simp [extv_apply_of_not _ x hx]) (fun x => ?_)
  rw [extv_apply]
  unfold locX locM ιc
  split_ifs <;> simp

lemma qf_extv (r : Fin m) (M : Matrix (Orb → Bool) (Orb → Bool) ℂ) (u : EuclideanSpace ℂ (Cfg m)) :
    qf (locX r M) (extv u) = qf (locM r M) u := by
  unfold qf
  congr 1
  simp only [PiLp.inner_apply]
  symm
  refine sum_ιc _ _ (fun x hx => by simp [extv_apply_of_not _ x hx]) (fun z => ?_)
  rw [locX_extv, extv_apply]

lemma qf_sum {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) :
    qf (∑ i ∈ s, f i) v = ∑ i ∈ s, qf (f i) v := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [qf]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

end Bridge

/-! ### Spin counts on the sector -/


section Bridge2
variable {m : ℕ}

lemma nSpin_eq_sum (x : Occ m) (σ : Fin 2) :
    nSpin x σ = ∑ r : Fin m, nLoc (locOcc x r) σ := by
  simp only [nSpin, nLoc, locOcc]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm

lemma sum_nMinus2 (x : Cfg m) :
    ∑ r : Fin m, ((((nLoc (locOcc x.1 r) 0 + nLoc (locOcc x.1 r) 1 : ℕ) : ℂ)) - 2) = 0 := by
  have h0 := x.2.1
  have h1 := x.2.2
  rw [nSpin_eq_sum] at h0 h1
  rw [Finset.sum_sub_distrib]
  simp only [Nat.cast_add, Finset.sum_add_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, h0, h1]
  simp
  ring

lemma locM_diag_apply (r : Fin m) (d : (Orb → Bool) → ℂ) (y x : Cfg m) :
    locM r (Matrix.diagonal d) y x = if y = x then d (locOcc y.1 r) else 0 := by
  unfold locM
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    split_ifs with hc
    · rw [Matrix.diagonal_apply_ne]
      intro hloc
      apply hyx
      refine eq_of_locOcc y x fun r' => ?_
      by_cases hr : r' = r
      · subst hr; exact hloc
      · exact hc r' hr
    · rfl

lemma sum_locM_nMinus2 : ∑ r : Fin m, locM r nMinus2 = 0 := by
  ext y x
  rw [Matrix.sum_apply]
  simp only [nMinus2, locM_diag_apply, Matrix.zero_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    exact sum_nMinus2 y
  · simp [hyx]

lemma sum_qf_nMinus2 (u : EuclideanSpace ℂ (Cfg m)) : ∑ r : Fin m, qf (locM r nMinus2) u = 0 := by
  rw [← qf_sum, sum_locM_nMinus2]
  simp [qf]

end Bridge2

/-! ### The local state η -/


section EtaVt
variable {m : ℕ}

lemma etaLoc_apply (θ : ℝ) (y : Orb → Bool) :
    etaLoc θ y = if y = B2 then (Real.cos θ : ℂ) else if y = A2 then (-(Real.sin θ) : ℂ) else 0 := by
  unfold etaLoc
  simp only [PiLp.add_apply, PiLp.single_apply]
  by_cases h1 : y = B2
  · subst h1; simp [B2_ne_A2]
  · by_cases h2 : y = A2
    · subst h2; simp [B2_ne_A2.symm]
    · simp [h1, h2]

lemma etaLoc_ob (θ : ℝ) (u : Bool) :
    etaLoc θ (ob u) = ((H2Pair.eta θ (idx u) : ℝ) : ℂ) := by
  cases u <;> simp [etaLoc_apply, ob, idx, H2Pair.eta, B2_ne_A2.symm]

lemma etaLoc_eq_zero (θ : ℝ) (y : Orb → Bool) (h1 : y ≠ B2) (h2 : y ≠ A2) : etaLoc θ y = 0 := by
  simp [etaLoc_apply, h1, h2]

lemma norm_etaLoc (θ : ℝ) : ‖etaLoc θ‖ = 1 := by
  have h : ‖etaLoc θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ y : Orb → Bool, ‖etaLoc θ y‖ ^ 2
        = (if y = B2 then Real.cos θ ^ 2 else 0) + (if y = A2 then Real.sin θ ^ 2 else 0) := by
      intro y
      by_cases h1 : y = B2
      · subst h1
        rw [etaLoc_apply, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right B2_ne_A2, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, add_zero]
      · by_cases h2 : y = A2
        · subst h2
          rw [etaLoc_apply, ite_eq_right B2_ne_A2.symm, ite_eq_left rfl, ite_eq_right B2_ne_A2.symm, ite_eq_left rfl,
            norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_add]
        · simp [etaLoc_apply, h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Real.cos_sq_add_sin_sq θ
  have := norm_nonneg (etaLoc θ)
  nlinarith

lemma all_pair {x : Fin m → (Orb → Bool)} (h : ∀ r, x r = B2 ∨ x r = A2) :
    ∃ b : Fin m → Bool, x = fun r => ob (b r) := by
  refine ⟨fun r => decide (x r = A2), funext fun r => ?_⟩
  rcases h r with h1 | h1
  · have : x r ≠ A2 := by rw [h1]; exact B2_ne_A2
    simp [ob, h1]
  · simp [ob, h1]

lemma Vt_eq_zero (θ : ℝ) {x : Fin m → (Orb → Bool)} (h : ¬ ∀ r, x r = B2 ∨ x r = A2) :
    (Vt (etaLoc θ) : EuclideanSpace ℂ (Fin m → Orb → Bool)) x = 0 := by
  push Not at h
  obtain ⟨r, h1, h2⟩ := h
  show ∏ r, etaLoc θ (x r) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ r) (etaLoc_eq_zero θ _ h1 h2)

lemma Vt_ιc (θ : ℝ) (z : Cfg m) :
    (Vt (etaLoc θ) : EuclideanSpace ℂ (Fin m → Orb → Bool)) (ιc z)
      = prodState (fun _ => θ) z := by
  by_cases hz : ∀ r, locOcc z.1 r = B2 ∨ locOcc z.1 r = A2
  · obtain ⟨b, hb⟩ := all_pair (x := ιc z) hz
    have hzb : z = zc b := by
      refine eq_of_locOcc z (zc b) fun r => ?_
      rw [locOcc_zc]; exact congrFun hb r
    subst hzb
    rw [prodState_apply_zc]
    show ∏ r, etaLoc θ (locOcc (zc b).1 r) = _
    simp only [locOcc_zc, etaLoc_ob]
    push_cast
    rfl
  · have hz' : z ∉ Set.range (zc (m := m)) := by
      rintro ⟨b, rfl⟩
      apply hz; intro r; rw [locOcc_zc]
      cases b r <;> simp [ob]
    rw [prodState_apply_of_not_range _ _ hz']
    exact Vt_eq_zero θ hz

lemma Vt_eq_extv (θ : ℝ) :
    (Vt (etaLoc θ) : EuclideanSpace ℂ (Fin m → Orb → Bool)) = extv (prodState (fun _ => θ)) := by
  ext x
  by_cases hx : x ∈ Set.range (ιc (m := m))
  · obtain ⟨z, rfl⟩ := hx
    rw [extv_apply, Vt_ιc]
  · rw [extv_apply_of_not _ _ hx]
    apply Vt_eq_zero
    intro h
    obtain ⟨b, hb⟩ := all_pair h
    apply hx
    refine ⟨zc b, funext fun r => ?_⟩
    show locOcc (zc b).1 r = x r
    rw [locOcc_zc, hb]

end EtaVt

/-! ### Energies of product states -/


section Energy

lemma sum_supp (f : (Orb → Bool) → ℂ) (hf : ∀ y, y ≠ B2 → y ≠ A2 → f y = 0) :
    ∑ y, f y = f B2 + f A2 :=
  Finset.sum_eq_add B2 A2 B2_ne_A2 (fun y _ hy => hf y hy.1 hy.2) (by simp) (by simp)

lemma nLoc_B2 : nLoc B2 0 + nLoc B2 1 = 2 := by decide
lemma nLoc_A2 : nLoc A2 0 + nLoc A2 1 = 2 := by decide

lemma qf_nMinus2_etaLoc (θ : ℝ) : qf nMinus2 (etaLoc θ) = 0 := by
  unfold qf
  have : Matrix.toEuclideanLin nMinus2 (etaLoc θ) = 0 := by
    ext y
    rw [toEuclideanLin_apply'']
    simp only [nMinus2, Matrix.mulVec_diagonal]
    by_cases h1 : y = B2
    · subst h1; simp [nLoc_B2]
    · by_cases h2 : y = A2
      · subst h2; simp [nLoc_A2]
      · simp [etaLoc_eq_zero θ y h1 h2]
  rw [this]; simp

lemma qf_h_etaLoc {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) (θ : ℝ) :
    qf h (etaLoc θ) = H2Pair.energy EB EA J θ := by
  have hJ' : h B2 A2 = (J : ℂ) := by
    rw [← chem.herm.apply B2 A2, chem.blockJ]; simp
  have e1 : ∀ y, (h *ᵥ (etaLoc θ).ofLp) y = h y B2 * (Real.cos θ : ℂ) + h y A2 * (-(Real.sin θ) : ℂ) := by
    intro y
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_supp _ (fun x h1 h2 => by simp [show (etaLoc θ).ofLp x = 0 from etaLoc_eq_zero θ x h1 h2])]
    simp [etaLoc_apply, B2_ne_A2.symm]
  unfold qf
  rw [PiLp.inner_apply]
  simp only [toEuclideanLin_apply'', e1]
  rw [sum_supp _ (fun x h1 h2 => by simp [show (etaLoc θ).ofLp x = 0 from etaLoc_eq_zero θ x h1 h2])]
  simp only [etaLoc_apply, ite_true, B2_ne_A2, B2_ne_A2.symm, ite_false, chem.blockB, chem.blockA,
    chem.blockJ, hJ']
  unfold H2Pair.energy H2Pair.eta H2Pair.hpair
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RCLike.inner_apply, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]
  ring

end Energy

/-! ### Gap and width bounds for H0 -/


section Main
variable {m : ℕ}

lemma isHermitian_nMinus2 : nMinus2.IsHermitian := by
  unfold nMinus2
  rw [Matrix.isHermitian_diagonal_iff]
  intro y
  simp [IsSelfAdjoint]

lemma isHermitian_hprime {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} (hh : h.IsHermitian) (ζ : ℝ) :
    (h - (ζ : ℂ) • nMinus2).IsHermitian := by
  have h2 := isHermitian_nMinus2
  unfold Matrix.IsHermitian at *
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hh, h2]

/-- **Global gap/width bounds for `H0`** (the quadratic forms of the paper's `Σ_r (h'_r - e) ⪰ Δ_loc(1-Π P_r)`). -/
theorem H0_bounds {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) :
    ∃ e : ℝ, e = H2Pair.energy EB EA J (H2Pair.thg EB EA J) ∧
      (∀ u : EuclideanSpace ℂ (Cfg m),
        Dl * (‖u‖ ^ 2 - ‖inner ℂ (prodState (fun _ : Fin m => H2Pair.thg EB EA J)) u‖ ^ 2)
          ≤ qf (H0 (m := m) h) u - m * e * ‖u‖ ^ 2) ∧
      (∀ u : EuclideanSpace ℂ (Cfg m), qf (H0 (m := m) h) u - m * e * ‖u‖ ^ 2 ≤ m * w * ‖u‖ ^ 2) := by
  obtain ⟨ζ, e, hlow, hup, hq⟩ := chem.chempot
  set θ := H2Pair.thg EB EA J with hθ
  have hη := norm_etaLoc θ
  have hh' := isHermitian_hprime chem.herm ζ
  have he : e = H2Pair.energy EB EA J θ := by
    rw [← hq, qf_sub, qf_smul_real, qf_nMinus2_etaLoc, qf_h_etaLoc chem]; ring
  have hkey : ∀ u : EuclideanSpace ℂ (Cfg m), qf (H0 (m := m) h) u
      = ∑ r : Fin m, qf (locX r (h - (ζ : ℂ) • nMinus2)) (extv u) := by
    intro u
    simp only [locX_sub, locX_smul, qf_sub, qf_smul_real, qf_extv, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_qf_nMinus2, mul_zero, sub_zero]
    unfold H0
    rw [qf_sum]
  have hinner : ∀ u : EuclideanSpace ℂ (Cfg m),
      inner ℂ (Vt (etaLoc θ) : EuclideanSpace ℂ (Fin m → Orb → Bool)) (extv u)
        = inner ℂ (prodState (fun _ : Fin m => θ)) u := by
    intro u; rw [Vt_eq_extv, inner_extv]
  refine ⟨e, he, ?_, ?_⟩
  · intro u
    have hb := (tensor_sum_bounds (R := Fin m) hh' hη hlow hup chem.Dl_pos.le (extv u)).1
    rw [norm_extv, hinner, Fintype.card_fin, ← hkey] at hb
    exact hb
  · intro u
    have hb := (tensor_sum_bounds (R := Fin m) hh' hη hlow hup chem.Dl_pos.le (extv u)).2
    rw [norm_extv, Fintype.card_fin, ← hkey] at hb
    exact hb

end Main

/-! ### Reference spectrum -/


section Final
variable {m : ℕ}

lemma norm_sq_prodState_zc (θ : ℝ) (b : Fin m → Bool) :
    ‖prodState (fun _ : Fin m => θ) (zc b)‖ ^ 2 = H2Group.mu (Real.sin θ ^ 2) b := by
  rw [prodState_apply_zc, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
  unfold H2Group.mu
  refine Finset.prod_congr rfl fun r _ => ?_
  cases b r
  · simp [H2Pair.eta, Real.cos_sq']
  · simp [H2Pair.eta]

/-- **Reference spectrum of the decoupled chain** (paper App. C.2, `eqn:h2-reference-spectrum`).
`H^(0) + c = c + Σ_r h^(r)` on the `N_α = N_β = m` sector is the Hamiltonian of a `Setting`
(unique ground state) with ground energy `c + m e_loc`, gap `≥ Δ_loc`, width `≤ m w`, and ground
state the product `⊗ η(θ_g)` up to phase. -/
theorem exists_setting_H0 {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) [Nontrivial (Cfg m)] (c : ℝ) :
    ∃ P0 : Setting (Cfg m),
      P0.H = H0 (m := m) h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) ∧
      P0.E0 = c + m * H2Pair.energy EB EA J (H2Pair.thg EB EA J) ∧
      Dl ≤ P0.gap ∧ P0.width ≤ m * w ∧
      (∀ z, ‖P0.g z‖ = ‖prodState (fun _ : Fin m => H2Pair.thg EB EA J) z‖) ∧
      (∀ b : Fin m → Bool, ‖P0.g (zc b)‖ ^ 2 = H2Group.mu (H2Adv.qq EB EA J) b) ∧
      (∀ z, z ∉ Set.range (zc (m := m)) → P0.g z = 0) := by
  obtain ⟨e, he, hl, hu⟩ := H0_bounds (m := m) chem
  set θ := H2Pair.thg EB EA J with hθ
  set v := prodState (fun _ : Fin m => θ) with hvdef
  have hv : ‖v‖ = 1 := norm_prodState _
  have hH : (H0 (m := m) h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)).IsHermitian := by
    have h1 := H0_isHermitian (m := m) chem.herm
    unfold Matrix.IsHermitian at *
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1]
  have hqH : ∀ u, qf (H0 (m := m) h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) u
      = qf (H0 (m := m) h) u + c * ‖u‖ ^ 2 := by
    intro u; rw [qf_add, qf_smul_real, qf_one]
  have hve : qf (H0 (m := m) h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v = c + m * e := by
    rw [hqH, hv, hvdef, qf_H0_prodState chem, ← he]
    simp; ring
  obtain ⟨P0, hP1, hP2, hP3, hP4, hP5⟩ := exists_setting_of_gap hH hv (e := c + m * e) (Dl := Dl)
    (W := m * w) chem.Dl_pos hve
    (fun u => by rw [hqH]; have := hl u; nlinarith)
    (fun u => by rw [hqH]; have := hu u; nlinarith)
  refine ⟨P0, hP1, ?_, hP3, hP4, hP5, ?_, ?_⟩
  · rw [hP2, he]
  · intro b
    rw [hP5, hvdef, norm_sq_prodState_zc]
    rfl
  · intro z hz
    have h0 : ‖P0.g z‖ = 0 := by
      rw [hP5, hvdef, prodState_apply_of_not_range _ z hz]; simp
    exact norm_eq_zero.1 h0

end Final

end H2C
end ASQCI
