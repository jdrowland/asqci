import ASQCI.Core.Setting

/-!
# Compressed Hamiltonians and the Rayleigh-Ritz bridge

Relates the energy `E(S)` of a configuration set `S` (an infimum of Rayleigh quotients over vectors
supported on `S`, defined in `ASQCI.Core.Setting`) to the lowest eigenvalue `lamMin` of the compressed
matrix `H_S = [⟨b|H|c⟩]_{b,c ∈ S}` diagonalised in Algorithm 1 (`ES_eq_lamMin`).  Also proves
Rayleigh-Ritz monotonicity `S ⊆ S' → E(S') ≤ E(S)` (`ES_anti`) and the bounds `E0 ≤ E(S) ≤ Emax`.
-/
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
namespace ASQCI
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- compressed matrix `H_S = [⟨b|H|c⟩]_{b,c∈S}` -/
def compress (H : Matrix Z Z ℂ) (S : Finset Z) : Matrix S S ℂ := H.submatrix (↑) (↑)

omit [Fintype Z] [DecidableEq Z] in
lemma compress_herm {H : Matrix Z Z ℂ} (h : H.IsHermitian) (S : Finset Z) :
    (compress H S).IsHermitian := by
  unfold compress; exact h.submatrix _

/-- restriction to `S` -/
def restr (S : Finset Z) (v : EuclideanSpace ℂ Z) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 (fun s => v s)

/-- extension by zero -/
noncomputable def extz (S : Finset Z) (w : EuclideanSpace ℂ S) : EuclideanSpace ℂ Z :=
  WithLp.toLp 2 (fun z => if h : z ∈ S then w ⟨z, h⟩ else 0)

lemma qf_expl (M : Matrix Z Z ℂ) (v : EuclideanSpace ℂ Z) :
    qf M v = (∑ z, (starRingEnd ℂ) (v z) * ∑ y, M z y * v y).re := by
  unfold qf
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq Z] in
lemma sum_supp {S : Finset Z} (f : Z → ℂ) (hf : ∀ z, z ∉ S → f z = 0) :
    ∑ z, f z = ∑ s : S, f s := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun z _ hz => hf z hz)]
  exact (Finset.sum_coe_sort S f).symm

lemma qf_restr (H : Matrix Z Z ℂ) (S : Finset Z) (v : EuclideanSpace ℂ Z)
    (hv : ∀ z, z ∉ S → v z = 0) : qf H v = qf (compress H S) (restr S v) := by
  rw [qf_expl, qf_expl]
  congr 1
  rw [sum_supp _ (fun z hz => by simp [hv z hz])]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [sum_supp (S := S) _ (fun z hz => by simp [hv z hz])]
  rfl

omit [DecidableEq Z] in
lemma norm_restr (S : Finset Z) (v : EuclideanSpace ℂ Z) (hv : ∀ z, z ∉ S → v z = 0) :
    ‖restr S v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have := sum_supp (S := S) (fun z => ((‖v z‖ ^ 2 : ℝ) : ℂ)) (fun z hz => by simp [hv z hz])
  exact_mod_cast this.symm

omit [Fintype Z] in
lemma restr_extz (S : Finset Z) (w : EuclideanSpace ℂ S) : restr S (extz S w) = w := by
  ext s; simp [restr, extz]

omit [Fintype Z] in
lemma extz_zero (S : Finset Z) (w : EuclideanSpace ℂ S) : ∀ z, z ∉ S → extz S w z = 0 := by
  intro z hz; simp [extz, hz]


/-- `λ_min(H_S)`: smallest eigenvalue of the compressed matrix (Algorithm 1: `E_j`). -/
noncomputable def lamMin {H : Matrix Z Z ℂ} (hH : H.IsHermitian) (S : Finset Z)
    (hS : S.Nonempty) : ℝ :=
  haveI : Nonempty S := hS.to_subtype
  Finset.univ.inf' Finset.univ_nonempty (compress_herm hH S).eigenvalues

omit [Fintype Z] in
lemma lamMin_le {H : Matrix Z Z ℂ} (hH : H.IsHermitian) {S : Finset Z} (hS : S.Nonempty)
    (i : S) : lamMin hH S hS ≤ (compress_herm hH S).eigenvalues i := by
  unfold lamMin
  exact Finset.inf'_le _ (Finset.mem_univ i)

omit [Fintype Z] in
lemma exists_lamMin {H : Matrix Z Z ℂ} (hH : H.IsHermitian) {S : Finset Z} (hS : S.Nonempty) :
    ∃ i : S, (compress_herm hH S).eigenvalues i = lamMin hH S hS := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset S))
    Finset.univ_nonempty (compress_herm hH S).eigenvalues
  exact ⟨i, h.symm⟩

omit [Fintype Z] in
lemma lamMin_mul_le_qf {H : Matrix Z Z ℂ} (hH : H.IsHermitian) {S : Finset Z}
    (hS : S.Nonempty) (w : EuclideanSpace ℂ S) :
    lamMin hH S hS * ‖w‖ ^ 2 ≤ qf (compress H S) w := by
  have hc := compress_herm hH S
  have hb : ∀ i, Matrix.toEuclideanLin (compress H S) (hc.eigenvectorBasis i)
      = ((hc.eigenvalues i : ℝ) : ℂ) • hc.eigenvectorBasis i := by
    intro i
    have := hc.mulVec_eigenvectorBasis i
    ext z
    have h2 := congrFun this z
    simpa [Matrix.toLpLin_apply, Complex.real_smul] using h2
  rw [qf_eq_expand hc hc.eigenvectorBasis hc.eigenvalues hb w, ← sum_sq_inner hc.eigenvectorBasis w,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (lamMin_le hH hS i) (sq_nonneg _)

/-- **Bridge** (Algorithm 1): `E(S) = λ_min(H_S)` for any Hermitian `H` and nonempty `S`. -/
theorem ES_eq_lamMin {H : Matrix Z Z ℂ} (hH : H.IsHermitian) {S : Finset Z}
    (hS : S.Nonempty) : ES H S = lamMin hH S hS := by
  have hc := compress_herm hH S
  have hray : ∀ v ∈ suppSet S, lamMin hH S hS ≤ rayleigh H v := by
    intro v hv
    obtain ⟨hv0, hvS⟩ := hv
    have hn : 0 < ‖v‖ ^ 2 := by positivity
    unfold rayleigh
    rw [le_div_iff₀ hn, qf_restr H S v hvS, ← norm_restr S v hvS]
    exact lamMin_mul_le_qf hH hS _
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_lamMin hH hS
    set w := hc.eigenvectorBasis i with hw
    have hw1 : ‖w‖ = 1 := hc.eigenvectorBasis.orthonormal.1 i
    have hb : Matrix.toEuclideanLin (compress H S) w = ((hc.eigenvalues i : ℝ) : ℂ) • w := by
      have := hc.mulVec_eigenvectorBasis i
      ext z
      have h2 := congrFun this z
      simpa [hw, Matrix.toLpLin_apply, Complex.real_smul] using h2
    have hq : qf (compress H S) w = hc.eigenvalues i := by
      unfold qf
      rw [hb, inner_smul_right]
      have : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [this, hw1]; simp
    have hmem : extz S w ∈ suppSet S := by
      refine ⟨?_, extz_zero S w⟩
      intro h0
      have := restr_extz S w
      rw [h0] at this
      have h1 : ‖w‖ = 0 := by
        rw [← this]; have : restr S (0 : EuclideanSpace ℂ Z) = 0 := by ext s; simp [restr]
        rw [this]; simp
      rw [hw1] at h1; norm_num at h1
    have hnorm : ‖extz S w‖ = 1 := by
      rw [← norm_restr S _ (extz_zero S w), restr_extz]; exact hw1
    have : rayleigh H (extz S w) = hc.eigenvalues i := by
      unfold rayleigh
      rw [qf_restr H S _ (extz_zero S w), restr_extz, hnorm, hq]; simp
    calc ES H S ≤ rayleigh H (extz S w) := by
          refine csInf_le ⟨lamMin hH S hS, ?_⟩ ⟨_, hmem, rfl⟩
          rintro _ ⟨v, hv, rfl⟩; exact hray v hv
      _ = _ := by rw [this, hi]
  · exact le_csInf ((suppSet_nonempty hS).image _)
      (by rintro _ ⟨v, hv, rfl⟩; exact hray v hv)

/-- Rayleigh–Ritz monotonicity: `S ⊆ S'` (nonempty `S`) implies `E(S') ≤ E(S)`. -/
theorem ES_anti {H : Matrix Z Z ℂ} (hH : H.IsHermitian) {S S' : Finset Z}
    (hS : S.Nonempty) (hSS : S ⊆ S') : ES H S' ≤ ES H S := by
  have hS' : S'.Nonempty := hS.mono hSS
  have hray : ∀ v ∈ suppSet S', lamMin hH S' hS' ≤ rayleigh H v := by
    intro v hv
    obtain ⟨hv0, hvS⟩ := hv
    have hn : 0 < ‖v‖ ^ 2 := by positivity
    unfold rayleigh
    rw [le_div_iff₀ hn, qf_restr H S' v hvS, ← norm_restr S' v hvS]
    exact lamMin_mul_le_qf hH hS' _
  have hbdd : BddBelow ((fun v => rayleigh H v) '' suppSet S') :=
    ⟨lamMin hH S' hS', by rintro _ ⟨v, hv, rfl⟩; exact hray v hv⟩
  exact csInf_le_csInf hbdd ((suppSet_nonempty hS).image _)
    (Set.image_mono fun v hv => ⟨hv.1, fun z hz => hv.2 z (fun h => hz (hSS h))⟩)

/-- `E(S) ≥ E0` and `E(S) ≤ Emax` for nonempty `S`. -/
theorem Setting.ES_bounds [Nontrivial Z] (P : Setting Z) {S : Finset Z} (hS : S.Nonempty) :
    P.E0 ≤ ES P.H S ∧ ES P.H S ≤ P.Emax := by
  refine ⟨P.E0_le_ES hS, ?_⟩
  obtain ⟨v, hv⟩ := suppSet_nonempty hS
  exact (P.ES_le hv).trans (P.rayleigh_le_Emax hv.1)

end ASQCI
