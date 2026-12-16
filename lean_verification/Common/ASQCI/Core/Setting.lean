import Mathlib

/-!
# The ASQCI setting

The standing model of paper Sec. 3: a Hermitian Hamiltonian `H` on the finite configuration space `Z`
of a symmetry sector with a simple ground state (`Setting`), together with the derived spectral data
`E0`, `E1`, `Emax`, gap `Δ`, width `W` and ground-state probabilities `μ_z = |⟨z|g⟩|²`.  Proves the
Rayleigh-quotient inequalities in the eigenbasis (`gap_bound`, `width_bound`, `rayleigh_bounds`,
`prod_nonneg`) and defines `E(S)`, the lowest Rayleigh quotient over vectors supported on `S`, with
its basic bounds.
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace ASQCI

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Quadratic form `Re ⟨v, M v⟩` on `EuclideanSpace ℂ Z`. -/
noncomputable def qf (M : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) : ℝ :=
  RCLike.re (inner ℂ v (Matrix.toEuclideanLin M v))

lemma qf_eq_expand {M : Matrix Z Z ℂ} (hM : M.IsHermitian)
    (b : OrthonormalBasis Z ℂ (EuclideanSpace ℂ Z)) (μ : Z → ℝ)
    (hb : ∀ i, Matrix.toEuclideanLin M (b i) = (μ i : ℂ) • b i)
    (v : EuclideanSpace ℂ Z) :
    qf M v = ∑ i, μ i * ‖inner ℂ (b i) v‖ ^ 2 := by
  have hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  unfold qf
  rw [← OrthonormalBasis.sum_inner_mul_inner b v (Matrix.toEuclideanLin M v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : inner ℂ (b i) (Matrix.toEuclideanLin M v) = (μ i : ℂ) * inner ℂ (b i) v := by
    rw [← hsym (b i) v, hb i, inner_smul_left]; simp
  rw [h1]
  have hc : inner ℂ v (b i) * inner ℂ (b i) v = ((‖inner ℂ (b i) v‖ ^ 2 : ℝ) : ℂ) := by
    have := Complex.conj_mul' (inner ℂ (b i) v)
    rw [inner_conj_symm v (b i)] at this
    rw [this]; push_cast; rfl
  rw [mul_left_comm, hc, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _


omit [DecidableEq Z] in
/-- Parseval: `∑ i, |⟨b i, v⟩|² = ‖v‖²` for an orthonormal basis `b`. -/
lemma sum_sq_inner (b : OrthonormalBasis Z ℂ (EuclideanSpace ℂ Z)) (v : EuclideanSpace ℂ Z) :
    ∑ i, ‖inner ℂ (b i) v‖ ^ 2 = ‖v‖ ^ 2 := b.sum_sq_norm_inner_right v

/-- **Setting** (paper Sec. 3): a Hermitian Hamiltonian on the finite configuration space `Z`
of the symmetry sector, with a unique (simple) ground state.  The ground level is the eigenvalue
with index `i0` of the spectral decomposition `hH.eigenvalues`; uniqueness is
`eigenvalues i0 < eigenvalues i` for `i ≠ i0` (this implies it is the minimum).  All other
spectral data (`E0`, `E1`, `Emax`, `g`, `Δ`, `W`) are *derived* from Mathlib's eigen-data. -/
structure Setting (Z : Type*) [Fintype Z] [DecidableEq Z] where
  H : Matrix Z Z ℂ
  herm : H.IsHermitian
  i0 : Z
  unique : ∀ i, i ≠ i0 → herm.eigenvalues i0 < herm.eigenvalues i

namespace Setting

variable (P : Setting Z)

/-- eigenbasis of `H` -/
noncomputable def b : OrthonormalBasis Z ℂ (EuclideanSpace ℂ Z) := P.herm.eigenvectorBasis
/-- eigenvalues (indexed by `Z`) -/
noncomputable def lam : Z → ℝ := P.herm.eigenvalues
/-- the unique ground state `|g⟩` -/
noncomputable def g : EuclideanSpace ℂ Z := P.b P.i0
/-- ground-state energy -/
noncomputable def E0 : ℝ := P.lam P.i0
/-- highest energy `E_max` -/
noncomputable def Emax [Nonempty Z] : ℝ := Finset.univ.sup' Finset.univ_nonempty P.lam
/-- first excited energy `E_1 = min_{i ≠ i0} λ_i` (needs a second basis state). -/
noncomputable def E1 [Nontrivial Z] : ℝ :=
  (Finset.univ.erase P.i0).inf'
    (by obtain ⟨j, hj⟩ := exists_ne P.i0; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩)
    P.lam
/-- spectral gap `Δ = E1 - E0` -/
noncomputable def gap [Nontrivial Z] : ℝ := P.E1 - P.E0
/-- spectral width `W = Emax - E0` -/
noncomputable def width [Nontrivial Z] : ℝ := P.Emax - P.E0
/-- ground-state probability of configuration `z`: `μ_z = |⟨z|g⟩|²` -/
noncomputable def mu (z : Z) : ℝ := ‖P.g z‖ ^ 2

lemma toEuclideanLin_b (i : Z) :
    Matrix.toEuclideanLin P.H (P.b i) = (P.lam i : ℂ) • P.b i := by
  have := P.herm.mulVec_eigenvectorBasis i
  ext z
  have h2 := congrFun this z
  simpa [Setting.b, Setting.lam, Matrix.toLpLin_apply, Complex.real_smul] using h2

lemma E0_le_lam (i : Z) : P.E0 ≤ P.lam i := by
  by_cases h : i = P.i0
  · subst h; exact le_rfl
  · exact (P.unique i h).le

lemma E0_lt_lam {i : Z} (h : i ≠ P.i0) : P.E0 < P.lam i := P.unique i h

lemma lam_le_Emax [Nonempty Z] (i : Z) : P.lam i ≤ P.Emax :=
  Finset.le_sup' P.lam (Finset.mem_univ i)

lemma E1_le_lam [Nontrivial Z] {i : Z} (h : i ≠ P.i0) : P.E1 ≤ P.lam i :=
  Finset.inf'_le P.lam (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

lemma E0_lt_E1 [Nontrivial Z] : P.E0 < P.E1 := by
  unfold E1
  rw [Finset.lt_inf'_iff]
  intro i hi
  exact P.E0_lt_lam (Finset.mem_erase.mp hi).1

/-- `E1` is attained by some eigenvalue other than the ground one. -/
lemma exists_E1 [Nontrivial Z] : ∃ i, i ≠ P.i0 ∧ P.lam i = P.E1 := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.erase P.i0)
    (by obtain ⟨j, hj⟩ := exists_ne P.i0; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩)
    P.lam
  exact ⟨i, (Finset.mem_erase.mp hi).1, h.symm⟩

lemma gap_pos [Nontrivial Z] : 0 < P.gap := sub_pos.mpr P.E0_lt_E1

lemma E0_le_Emax [Nontrivial Z] : P.E0 ≤ P.Emax := P.lam_le_Emax P.i0

lemma E1_le_Emax [Nontrivial Z] : P.E1 ≤ P.Emax := by
  obtain ⟨i, _, h⟩ := P.exists_E1
  rw [← h]; exact P.lam_le_Emax i

lemma gap_le_width [Nontrivial Z] : P.gap ≤ P.width := by
  unfold gap width; linarith [P.E1_le_Emax]

lemma width_pos [Nontrivial Z] : 0 < P.width := lt_of_lt_of_le P.gap_pos P.gap_le_width

/-- `H g = E0 g` -/
lemma H_g : Matrix.toEuclideanLin P.H P.g = (P.E0 : ℂ) • P.g := P.toEuclideanLin_b P.i0

lemma norm_g : ‖P.g‖ = 1 := P.b.orthonormal.1 P.i0

/-- `Σ μ_z = 1`. -/
lemma sum_mu : ∑ z, P.mu z = 1 := by
  have h := P.norm_g
  have h2 : ‖P.g‖ ^ 2 = ∑ z, ‖P.g z‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  unfold mu; rw [← h2, h]; norm_num

lemma mu_nonneg (z : Z) : 0 ≤ P.mu z := sq_nonneg _

/-- Rayleigh expansion in the eigenbasis -/
lemma qf_H (v : EuclideanSpace ℂ Z) :
    qf P.H v = ∑ i, P.lam i * ‖inner ℂ (P.b i) v‖ ^ 2 :=
  qf_eq_expand P.herm P.b P.lam P.toEuclideanLin_b v

/-- overlap with the ground state -/
lemma ground_term (v : EuclideanSpace ℂ Z) :
    ‖inner ℂ P.g v‖ ^ 2 = ‖inner ℂ (P.b P.i0) v‖ ^ 2 := rfl

/-- decomposition `‖v‖² - |⟨g,v⟩|² = Σ_{i ≠ i0} |⟨b_i,v⟩|²`, in a form convenient for sums -/
lemma tail_eq (v : EuclideanSpace ℂ Z) :
    ‖v‖ ^ 2 - ‖inner ℂ P.g v‖ ^ 2
      = ∑ i, (‖inner ℂ (P.b i) v‖ ^ 2 - if i = P.i0 then ‖inner ℂ (P.b i) v‖ ^ 2 else 0) := by
  rw [Finset.sum_sub_distrib, sum_sq_inner, Finset.sum_ite_eq' Finset.univ P.i0]
  simp [g]

lemma qf_sub (v : EuclideanSpace ℂ Z) :
    qf P.H v - P.E0 * ‖v‖ ^ 2 = ∑ i, (P.lam i - P.E0) * ‖inner ℂ (P.b i) v‖ ^ 2 := by
  rw [P.qf_H, ← sum_sq_inner P.b v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- (i) `⟨v,(H-E0)v⟩ ≥ Δ (‖v‖² - |⟨g,v⟩|²)` -/
theorem gap_bound [Nontrivial Z] (v : EuclideanSpace ℂ Z) :
    P.gap * (‖v‖ ^ 2 - ‖inner ℂ P.g v‖ ^ 2) ≤ qf P.H v - P.E0 * ‖v‖ ^ 2 := by
  rw [P.qf_sub, P.tail_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i = P.i0
  · subst h
    have : P.lam P.i0 = P.E0 := rfl
    simp [this]
  · have := P.E1_le_lam h
    have h2 : 0 ≤ ‖inner ℂ (P.b i) v‖ ^ 2 := sq_nonneg _
    simp only [h, ite_false, sub_zero]
    unfold gap; nlinarith

/-- (ii) `⟨v,(H-E0)v⟩ ≤ W (‖v‖² - |⟨g,v⟩|²)` -/
theorem width_bound [Nontrivial Z] (v : EuclideanSpace ℂ Z) :
    qf P.H v - P.E0 * ‖v‖ ^ 2 ≤ P.width * (‖v‖ ^ 2 - ‖inner ℂ P.g v‖ ^ 2) := by
  rw [P.qf_sub, P.tail_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i = P.i0
  · subst h
    have : P.lam P.i0 = P.E0 := rfl
    simp [this]
  · have := P.lam_le_Emax i
    have h2 : 0 ≤ ‖inner ℂ (P.b i) v‖ ^ 2 := sq_nonneg _
    simp only [h, ite_false, sub_zero]
    unfold width; nlinarith

/-- (iv) `E0 ‖v‖² ≤ ⟨v,Hv⟩ ≤ Emax ‖v‖²`. -/
theorem rayleigh_bounds [Nontrivial Z] (v : EuclideanSpace ℂ Z) :
    P.E0 * ‖v‖ ^ 2 ≤ qf P.H v ∧ qf P.H v ≤ P.Emax * ‖v‖ ^ 2 := by
  rw [P.qf_H, ← sum_sq_inner P.b v, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.E0_le_lam i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.lam_le_Emax i) (sq_nonneg _)⟩

/-- the matrix `(H - E0)(H - E1)` -/
noncomputable def HH [Nontrivial Z] : Matrix Z Z ℂ :=
  (P.H - (P.E0 : ℂ) • (1 : Matrix Z Z ℂ)) * (P.H - (P.E1 : ℂ) • (1 : Matrix Z Z ℂ))

lemma HH_herm [Nontrivial Z] : P.HH.IsHermitian := by
  have h1 : (P.H - (P.E0 : ℂ) • (1 : Matrix Z Z ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, P.herm.eq, Matrix.conjTranspose_smul]; simp
  have h2 : (P.H - (P.E1 : ℂ) • (1 : Matrix Z Z ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, P.herm.eq, Matrix.conjTranspose_smul]; simp
  unfold Matrix.IsHermitian HH
  rw [Matrix.conjTranspose_mul, h1.eq, h2.eq]
  have : Commute (P.H - (P.E0 : ℂ) • (1 : Matrix Z Z ℂ)) (P.H - (P.E1 : ℂ) • (1 : Matrix Z Z ℂ)) := by
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul]
    module
  exact this.eq.symm

lemma HH_b [Nontrivial Z] (i : Z) :
    Matrix.toEuclideanLin P.HH (P.b i) = (((P.lam i - P.E0) * (P.lam i - P.E1) : ℝ) : ℂ) • P.b i := by
  have h := P.toEuclideanLin_b i
  have hm : ∀ (c : ℂ), Matrix.toEuclideanLin (P.H - c • (1 : Matrix Z Z ℂ)) (P.b i)
      = ((P.lam i : ℂ) - c) • P.b i := by
    intro c
    rw [map_sub, LinearMap.sub_apply, h]
    have : Matrix.toEuclideanLin (c • (1 : Matrix Z Z ℂ)) (P.b i) = c • P.b i := by
      rw [map_smul, Matrix.toLpLin_one]; rfl
    rw [this, sub_smul]
  unfold HH
  rw [show Matrix.toEuclideanLin ((P.H - (P.E0 : ℂ) • (1 : Matrix Z Z ℂ)) * (P.H - (P.E1 : ℂ) • (1 : Matrix Z Z ℂ))) = (Matrix.toEuclideanLin (P.H - (P.E0 : ℂ) • (1 : Matrix Z Z ℂ))) ∘ₗ (Matrix.toEuclideanLin (P.H - (P.E1 : ℂ) • (1 : Matrix Z Z ℂ))) from Matrix.toLpLin_mul _ _ _ _ _, LinearMap.comp_apply, hm, map_smul, hm, smul_smul]
  push_cast; ring_nf

/-- (iii) `⟨v,(H-E0)(H-E1)v⟩ ≥ 0` -/
theorem prod_nonneg [Nontrivial Z] (v : EuclideanSpace ℂ Z) : 0 ≤ qf P.HH v := by
  rw [qf_eq_expand P.HH_herm P.b _ P.HH_b v]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  by_cases h : i = P.i0
  · subst h; have : P.lam P.i0 = P.E0 := rfl
    rw [this]; simp
  · exact mul_nonneg (sub_nonneg.mpr (P.E0_le_lam i))
      (sub_nonneg.mpr (P.E1_le_lam h))

end Setting

/-! ### Configuration sets and `E(S)` -/

/-- vectors supported on `S` (and nonzero) -/
def suppSet (S : Finset Z) : Set (EuclideanSpace ℂ Z) := {v | v ≠ 0 ∧ ∀ z, z ∉ S → v z = 0}

/-- Rayleigh quotient `⟨v,Hv⟩/⟨v,v⟩` -/
noncomputable def rayleigh (H : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) : ℝ := qf H v / ‖v‖ ^ 2

/-- `E(S)`: infimum of the Rayleigh quotient over nonzero vectors supported on `S`
(= lowest eigenvalue of `H` compressed to `span S`; `sInf ∅ = 0` is avoided by requiring
`S.Nonempty` in every lemma). -/
noncomputable def ES (H : Matrix Z Z ℂ) (S : Finset Z) : ℝ :=
  sInf ((fun v => rayleigh H v) '' suppSet S)

omit [Fintype Z] in
lemma suppSet_nonempty {S : Finset Z} (hS : S.Nonempty) : (suppSet S).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨EuclideanSpace.single s 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun w : EuclideanSpace ℂ Z => w s) h
    simp at this
  · intro z hz
    have : z ≠ s := fun h => hz (h ▸ hs)
    simp [this]

namespace Setting
variable (P : Setting Z)

lemma E0_le_rayleigh [Nontrivial Z] {v : EuclideanSpace ℂ Z} (hv : v ≠ 0) :
    P.E0 ≤ rayleigh P.H v := by
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  unfold rayleigh
  rw [le_div_iff₀ hn]; exact (P.rayleigh_bounds v).1

lemma rayleigh_le_Emax [Nontrivial Z] {v : EuclideanSpace ℂ Z} (hv : v ≠ 0) :
    rayleigh P.H v ≤ P.Emax := by
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  unfold rayleigh
  rw [div_le_iff₀ hn]; exact (P.rayleigh_bounds v).2

lemma bddBelow_rayleigh [Nontrivial Z] (S : Finset Z) :
    BddBelow ((fun v => rayleigh P.H v) '' suppSet S) :=
  ⟨P.E0, by rintro _ ⟨v, hv, rfl⟩; exact P.E0_le_rayleigh hv.1⟩

/-- `E(S) ≤ Rayleigh quotient` of any nonzero vector supported on `S`. -/
theorem ES_le [Nontrivial Z] {S : Finset Z} {v : EuclideanSpace ℂ Z} (hv : v ∈ suppSet S) :
    ES P.H S ≤ rayleigh P.H v :=
  csInf_le (P.bddBelow_rayleigh S) ⟨v, hv, rfl⟩

/-- `E0 ≤ E(S)` for nonempty `S`. -/
theorem E0_le_ES [Nontrivial Z] {S : Finset Z} (hS : S.Nonempty) : P.E0 ≤ ES P.H S :=
  le_csInf ((suppSet_nonempty hS).image _) (by rintro _ ⟨v, hv, rfl⟩; exact P.E0_le_rayleigh hv.1)

/-- `E(S) ≥ ` any lower bound on Rayleigh quotients (greatest-lower-bound property). -/
theorem le_ES [Nontrivial Z] {S : Finset Z} (hS : S.Nonempty) {c : ℝ}
    (h : ∀ v ∈ suppSet S, c ≤ rayleigh P.H v) : c ≤ ES P.H S :=
  le_csInf ((suppSet_nonempty hS).image _) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

end Setting
end ASQCI
