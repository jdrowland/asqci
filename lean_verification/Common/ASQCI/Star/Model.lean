import ASQCI.Core.Setting

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

/-!
# Star Hamiltonian family: model and spectral bounds (paper Prop. 1, App. C.1)

Model: `Cfg p = Fin (p+1) → Bool` (occupations; site `0` = hub, `Fin.succ ℓ` = leaf `ℓ+1`),
`starH σ = diag((p+1)(Q-1)² + Σ d_i n_i) - Σ t_i · σ_i · (hub-leaf exchange)`.
The sign field `σ` covers both the spin (`σ ≡ 1`, `signOK_spin`) and the fermionic Jordan-Wigner
(`jwSign`, `signOK_jw`) readings of `a_0† a_i + h.c.`; all results hold for any `SignOK σ`.
Theorems: `Q_sq_identity`, `star_spectral_bounds` (full space), `star_sector_bounds` (Q = 1 block).
-/

namespace ASQCI
namespace StarModel

section abstract
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Abstract spectral lemma: `g` eigenvector with eigenvalue `e`, and `H ≥ c > e` on `g^⊥`. -/
theorem spectral_split [Nontrivial Z] {H : Matrix Z Z ℂ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℂ Z} (hg : g ≠ 0) {e c : ℝ}
    (hHg : Matrix.toEuclideanLin H g = (e : ℂ) • g) (hec : e < c)
    (hlow : ∀ v : EuclideanSpace ℂ Z, inner ℂ g v = 0 → c * ‖v‖ ^ 2 ≤ qf H v) :
    ∃ i0 : Z, hH.eigenvalues i0 = e ∧ ∀ i, i ≠ i0 → c ≤ hH.eigenvalues i := by
  set b := hH.eigenvectorBasis with hbdef
  have hb : ∀ i, Matrix.toEuclideanLin H (b i) = (hH.eigenvalues i : ℂ) • b i := by
    intro i
    have := hH.mulVec_eigenvectorBasis i
    ext z
    have h2 := congrFun this z
    simpa [hbdef, Matrix.toLpLin_apply, Complex.real_smul] using h2
  have hsym : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have key : ∀ i, inner ℂ g (b i) ≠ 0 → hH.eigenvalues i = e := by
    intro i hi
    have h1 : inner ℂ (Matrix.toEuclideanLin H g) (b i) = inner ℂ g (Matrix.toEuclideanLin H (b i)) :=
      hsym g (b i)
    rw [hHg, hb i, inner_smul_left, inner_smul_right] at h1
    simp only [Complex.conj_ofReal] at h1
    have : ((e : ℂ) - (hH.eigenvalues i : ℂ)) * inner ℂ g (b i) = 0 := by
      rw [sub_mul]; rw [h1]; ring
    rcases mul_eq_zero.mp this with h | h
    · have : (e : ℂ) = hH.eigenvalues i := sub_eq_zero.mp h
      exact_mod_cast this.symm
    · exact absurd h hi
  have qfb : ∀ i, qf H (b i) = hH.eigenvalues i := by
    intro i
    unfold qf
    rw [hb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have zero_case : ∀ i, inner ℂ g (b i) = 0 → c ≤ hH.eigenvalues i := by
    intro i hi
    have := hlow (b i) hi
    rw [b.orthonormal.1 i, qfb i] at this
    simpa using this
  have dich : ∀ i, hH.eigenvalues i = e ∨ c ≤ hH.eigenvalues i := by
    intro i
    by_cases h : inner ℂ g (b i) = 0
    · exact Or.inr (zero_case i h)
    · exact Or.inl (key i h)
  have nz : ∀ i, hH.eigenvalues i = e → inner ℂ g (b i) ≠ 0 := by
    intro i hi h0
    have := zero_case i h0
    linarith
  have hex : ∃ i, hH.eigenvalues i = e := by
    by_contra hne
    push Not at hne
    apply hg
    have h0 : ∀ i, inner ℂ (b i) g = 0 := by
      intro i
      by_contra h
      have h' : inner ℂ g (b i) ≠ 0 := by
        intro h''
        apply h
        rw [← inner_conj_symm, h'']; simp
      exact hne i (key i h')
    have := b.sum_repr' g
    rw [← this]
    simp [h0]
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨i0, hi0, fun i hi => ?_⟩
  rcases dich i with h | h
  · exfalso
    set a := inner ℂ g (b i0) with ha
    set a' := inner ℂ g (b i) with ha'
    have hane : a ≠ 0 := nz i0 hi0
    have ha'ne : a' ≠ 0 := nz i h
    set v : EuclideanSpace ℂ Z := a' • b i0 - a • b i with hv
    have hgv : inner ℂ g v = 0 := by
      rw [hv, inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have hHv : Matrix.toEuclideanLin H v = (e : ℂ) • v := by
      rw [hv, map_sub, map_smul, map_smul, hb i0, hb i, hi0, h, smul_sub, smul_comm a' (e:ℂ), smul_comm a (e:ℂ)]
    have hq : qf H v = e * ‖v‖ ^ 2 := by
      unfold qf
      rw [hHv, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have : (((‖v‖:ℂ)) ^ 2).re = ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
      simp [this]
    have hvn : v ≠ 0 := by
      intro h0
      have h11 : inner ℂ (b i0) (b i0) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp
      have : inner ℂ (b i0) v = a' := by
        rw [hv, inner_sub_right, inner_smul_right, inner_smul_right, h11,
          b.orthonormal.2 (Ne.symm hi)]
        simp
      rw [h0, inner_zero_right] at this
      exact ha'ne this.symm
    have hpos : 0 < ‖v‖ ^ 2 := by positivity
    have := hlow v hgv
    rw [hq] at this
    nlinarith
  · exact h

/-- If `H ≥ c` on `{w | w z0 = 0}`, `g z0 = 1`, `Hg = e g`, `e < c`, then `H ≥ c` on `g^⊥`. -/
theorem lowbound_of_coord {H : Matrix Z Z ℂ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℂ Z} {e c : ℝ} (z0 : Z) (hgz : g z0 = 1)
    (hHg : Matrix.toEuclideanLin H g = (e : ℂ) • g) (hec : e < c)
    (hw : ∀ w : EuclideanSpace ℂ Z, w z0 = 0 → c * ‖w‖ ^ 2 ≤ qf H w) :
    ∀ v : EuclideanSpace ℂ Z, inner ℂ g v = 0 → c * ‖v‖ ^ 2 ≤ qf H v := by
  intro v hv
  have hsym : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set a : ℂ := v z0 with ha
  set u : EuclideanSpace ℂ Z := v - a • g with hu
  have hu0 : u z0 = 0 := by simp [hu, hgz, ha]
  have hvg : inner ℂ v g = 0 := by rw [← inner_conj_symm, hv]; simp
  have hgHv : inner ℂ g (Matrix.toEuclideanLin H v) = 0 := by
    rw [← hsym g v, hHg, inner_smul_left, hv]; simp
  have hHu : Matrix.toEuclideanLin H u = Matrix.toEuclideanLin H v - (a * e) • g := by
    rw [hu, map_sub, map_smul, hHg, smul_smul]
  have hq : qf H u = qf H v + ‖a‖ ^ 2 * e * ‖g‖ ^ 2 := by
    unfold qf
    rw [hHu, hu]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hvg, hgHv,
      inner_self_eq_norm_sq_to_K]
    have h1 : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have : (starRingEnd ℂ) a * (a * (e:ℂ) * (((‖g‖:ℂ)) ^ 2)) = ((‖a‖ ^ 2 * e * ‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, ← mul_assoc, h1]; push_cast; ring
    refine (congrArg RCLike.re (?_ : _ = inner ℂ v (Matrix.toEuclideanLin H v)
      + ((‖a‖ ^ 2 * e * ‖g‖ ^ 2 : ℝ) : ℂ))).trans ?_
    · rw [← this]; ring_nf; rfl
    · rw [map_add]; simp [-Complex.ofReal_pow]
  have hn : ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖a‖ ^ 2 * ‖g‖ ^ 2 := by
    have hu' : u = v + (-a) • g := by rw [hu, neg_smul, sub_eq_add_neg]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v ((-a) • g)
      (by rw [inner_smul_right, hvg]; simp)
    rw [norm_smul, norm_neg] at h
    rw [hu', sq, h]; ring
  have := hw u hu0
  rw [hq, hn] at this
  have h3 : 0 ≤ (c - e) * (‖a‖ ^ 2 * ‖g‖ ^ 2) := by positivity
  nlinarith

/-- Any `Setting` with Hamiltonian `H` has ground energy `e` and `E1 ≥ c`. -/
theorem setting_spec [Nontrivial Z] (P : Setting Z)
    {g : EuclideanSpace ℂ Z} (hg : g ≠ 0) {e c : ℝ}
    (hHg : Matrix.toEuclideanLin P.H g = (e : ℂ) • g) (hec : e < c)
    (hlow : ∀ v : EuclideanSpace ℂ Z, inner ℂ g v = 0 → c * ‖v‖ ^ 2 ≤ qf P.H v) :
    P.E0 = e ∧ c ≤ P.E1 := by
  obtain ⟨i1, hi1, hrest⟩ := spectral_split P.herm hg hHg hec hlow
  have h01 : P.i0 = i1 := by
    by_contra hne
    have h1 := P.unique i1 (Ne.symm hne)
    have h2 := hrest P.i0 hne
    linarith
  subst h01
  refine ⟨hi1, ?_⟩
  unfold Setting.E1
  exact Finset.le_inf' _ _ fun i hi => hrest i (Finset.mem_erase.mp hi).1

/-- Existence of a `Setting` with Hamiltonian `H`. -/
theorem exists_setting [Nontrivial Z] {H : Matrix Z Z ℂ} (hH : H.IsHermitian)
    {g : EuclideanSpace ℂ Z} (hg : g ≠ 0) {e c : ℝ}
    (hHg : Matrix.toEuclideanLin H g = (e : ℂ) • g) (hec : e < c)
    (hlow : ∀ v : EuclideanSpace ℂ Z, inner ℂ g v = 0 → c * ‖v‖ ^ 2 ≤ qf H v) :
    ∃ P : Setting Z, P.H = H := by
  obtain ⟨i1, hi1, hrest⟩ := spectral_split hH hg hHg hec hlow
  refine ⟨⟨H, hH, i1, fun i hi => ?_⟩, rfl⟩
  have := hrest i hi
  linarith

end abstract

/-- Configurations (occupation patterns) of the `p+1` sites; site `0` is the hub, sites
`Fin.succ ℓ` (`ℓ : Fin p`) are the leaves. -/
abbrev Cfg (p : ℕ) := Fin (p + 1) → Bool

/-- occupation number `n_i ∈ {0,1}` -/
def occ {p : ℕ} (z : Cfg p) (i : Fin (p + 1)) : ℝ := if z i then 1 else 0

/-- total excitation number `Q` -/
def Qn {p : ℕ} (z : Cfg p) : ℕ := (univ.filter fun i => z i = true).card

/-- leaf energies: `d_1 = 8p`, `d_i = 1` (`i ≥ 2`); leaf `ℓ : Fin p` is the paper's leaf `ℓ+1`. -/
noncomputable def dco (p : ℕ) (ℓ : Fin p) : ℝ := if ℓ.val = 0 then 8 * p else 1
/-- couplings: `t_1 = 1`, `t_i = 1 - i/(2p)` (`i ≥ 2`) -/
noncomputable def tco (p : ℕ) (ℓ : Fin p) : ℝ := if ℓ.val = 0 then 1 else 1 - ((ℓ.val : ℝ) + 1) / (2 * p)

/-- diagonal part `(p+1)(Q-1)² + Σ d_i n_i` -/
noncomputable def dg (p : ℕ) (z : Cfg p) : ℝ :=
  (p + 1) * ((Qn z : ℝ) - 1) ^ 2 + ∑ ℓ : Fin p, dco p ℓ * occ z ℓ.succ

/-- the transposition of hub `0` and leaf `ℓ` -/
def sw {p : ℕ} (ℓ : Fin p) : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 ℓ.succ

/-- hub-leaf hopping `σ_ℓ(z)·(a_0† a_ℓ + h.c.)`: exchanges the occupations of hub and leaf `ℓ`
when they differ.  `σ` is the (Jordan-Wigner) sign; `σ ≡ 1` is the spin / hard-core-boson model. -/
def hopM {p : ℕ} (σ : Fin p → Cfg p → ℝ) (ℓ : Fin p) : Matrix (Cfg p) (Cfg p) ℂ :=
  fun z z' => if z' 0 ≠ z' ℓ.succ ∧ z = z' ∘ sw ℓ then (σ ℓ z' : ℂ) else 0

/-- sign hypotheses: `|σ| ≤ 1`, invariance under the exchange, and `σ = 1` on one-excitation
configurations (where no Jordan-Wigner string can contribute). -/
structure SignOK {p : ℕ} (σ : Fin p → Cfg p → ℝ) : Prop where
  abs_le : ∀ ℓ z, |σ ℓ z| ≤ 1
  symm : ∀ ℓ z, σ ℓ (z ∘ sw ℓ) = σ ℓ z
  one : ∀ ℓ z, Qn z = 1 → z 0 ≠ z ℓ.succ → σ ℓ z = 1

/-- The star Hamiltonian `H_n` on `2^{p+1}` configurations. -/
noncomputable def starH {p : ℕ} (σ : Fin p → Cfg p → ℝ) : Matrix (Cfg p) (Cfg p) ℂ :=
  diagonal (fun z => (dg p z : ℂ)) - ∑ ℓ : Fin p, (tco p ℓ : ℂ) • hopM σ ℓ

/-! ### (Q-1)² identity -/

lemma Qn_eq_sum {p : ℕ} (z : Cfg p) : (Qn z : ℝ) = ∑ i, occ z i := by
  unfold Qn occ
  rw [Finset.card_filter]
  push_cast
  rfl

lemma sq_sum_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, f i) ^ 2 = ∑ i, f i ^ 2 + 2 * ∑ i, ∑ k ∈ Finset.Ioi i, f i * f k := by
  rw [sq, Finset.sum_mul_sum]
  have h1 : ∀ i, ∑ k, f i * f k
      = ∑ k ∈ Finset.Iio i, f i * f k + (f i ^ 2 + ∑ k ∈ Finset.Ioi i, f i * f k) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k < i)]
    have e1 : Finset.univ.filter (fun k : Fin n => k < i) = Finset.Iio i := by ext k; simp
    have e2 : Finset.univ.filter (fun k : Fin n => ¬ k < i) = insert i (Finset.Ioi i) := by
      ext k; simp [le_iff_lt_or_eq]
    rw [e1, e2, Finset.sum_insert (by simp)]
    ring
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i, ∑ k ∈ Finset.Iio i, f i * f k = ∑ i, ∑ k ∈ Finset.Ioi i, f i * f k := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.Ioi k)]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    · intro x y; simp
  rw [h2]; ring

theorem Q_sq_identity {p : ℕ} (z : Cfg p) :
    ((Qn z : ℝ) - 1) ^ 2
      = 1 - ∑ i, occ z i + 2 * ∑ i, ∑ k ∈ Finset.Ioi i, occ z i * occ z k := by
  have hsq : ∀ i, occ z i ^ 2 = occ z i := by intro i; unfold occ; split_ifs <;> norm_num
  have := sq_sum_eq (occ z)
  rw [Qn_eq_sum]
  simp only [hsq] at this
  nlinarith [this]


/-! ### hopping lemmas -/

section hop
variable {p : ℕ}

lemma sw_apply_zero (ℓ : Fin p) : sw ℓ 0 = ℓ.succ := Equiv.swap_apply_left _ _
lemma sw_apply_succ (ℓ : Fin p) : sw ℓ ℓ.succ = 0 := Equiv.swap_apply_right _ _
lemma sw_sw (ℓ : Fin p) (k : Fin (p + 1)) : sw ℓ (sw ℓ k) = k := Equiv.swap_apply_self _ _ _

lemma comp_sw_sw (ℓ : Fin p) (z : Cfg p) : (z ∘ sw ℓ) ∘ sw ℓ = z := by
  funext k; simp [sw_sw]

/-- exchange of hub and leaf `ℓ` as a permutation of configurations -/
def swC (ℓ : Fin p) : Equiv.Perm (Cfg p) where
  toFun z := z ∘ sw ℓ
  invFun z := z ∘ sw ℓ
  left_inv z := comp_sw_sw ℓ z
  right_inv z := comp_sw_sw ℓ z

lemma hop_mulVec {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (ℓ : Fin p) (v : Cfg p → ℂ) (z : Cfg p) :
    (hopM σ ℓ *ᵥ v) z = if z 0 ≠ z ℓ.succ then (σ ℓ z : ℂ) * v (z ∘ sw ℓ) else 0 := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (z ∘ sw ℓ)]
  · unfold hopM
    have h0 : (z ∘ sw ℓ) 0 = z ℓ.succ := by simp [Function.comp, sw_apply_zero]
    have h1 : (z ∘ sw ℓ) ℓ.succ = z 0 := by simp [Function.comp, sw_apply_succ]
    beta_reduce
    rw [h0, h1, comp_sw_sw, hσ.symm]
    by_cases h : z 0 ≠ z ℓ.succ
    · have h' : z ℓ.succ ≠ z 0 := fun e => h e.symm
      simp [h, h']
    · have h' : ¬ z ℓ.succ ≠ z 0 := fun e => h (fun e' => e e'.symm)
      simp [h, h']
  · intro z' _ hz'
    unfold hopM
    have : ¬ (z' 0 ≠ z' ℓ.succ ∧ z = z' ∘ sw ℓ) := by
      rintro ⟨_, h⟩
      apply hz'
      rw [h, comp_sw_sw]
    simp [this]
  · simp

lemma toEuclideanLin_apply' {Z : Type*} [Fintype Z] [DecidableEq Z] (M : Matrix Z Z ℂ)
    (v : EuclideanSpace ℂ Z) (z : Z) :
    (Matrix.toEuclideanLin M v) z = (M *ᵥ v.ofLp) z := by
  simp [Matrix.toLpLin_apply]

lemma inner_toEuclideanLin {Z : Type*} [Fintype Z] [DecidableEq Z] (M : Matrix Z Z ℂ)
    (v : EuclideanSpace ℂ Z) :
    inner ℂ v (Matrix.toEuclideanLin M v) = ∑ z, (starRingEnd ℂ) (v z) * (M *ᵥ v.ofLp) z := by
  simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Key bound: `‖⟨v, hop_ℓ v⟩‖ ≤ Σ_{z : z_0 ≠ z_ℓ, P z} |v_z|²`, provided the hopping partners
of configurations outside `P` carry no amplitude. -/
lemma hop_inner_le {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (ℓ : Fin p) (v : EuclideanSpace ℂ (Cfg p))
    (P : Cfg p → Prop) [DecidablePred P] (hP : ∀ z, P (z ∘ sw ℓ) ↔ P z)
    (hz : ∀ z, z 0 ≠ z ℓ.succ → ¬ P z → ‖v z‖ * ‖v (z ∘ sw ℓ)‖ = 0) :
    ‖inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v)‖
      ≤ ∑ z, (if z 0 ≠ z ℓ.succ ∧ P z then ‖v z‖ ^ 2 else 0) := by
  rw [inner_toEuclideanLin]
  set F : Cfg p → ℝ := fun z => if z 0 ≠ z ℓ.succ ∧ P z then ‖v z‖ ^ 2 else 0 with hF
  have hFsw : ∑ z, F (swC ℓ z) = ∑ z, F z := Equiv.sum_comp (swC ℓ) F
  have hterm : ∀ z, ‖(starRingEnd ℂ) (v z) * (hopM σ ℓ *ᵥ v.ofLp) z‖
      ≤ (F z + F (swC ℓ z)) / 2 := by
    intro z
    rw [hop_mulVec hσ ℓ]
    have hFs : F (swC ℓ z) = if z 0 ≠ z ℓ.succ ∧ P z then ‖v (z ∘ sw ℓ)‖ ^ 2 else 0 := by
      simp only [hF, swC, Equiv.coe_fn_mk]
      have h0 : (z ∘ sw ℓ) 0 = z ℓ.succ := by simp [Function.comp, sw_apply_zero]
      have h1 : (z ∘ sw ℓ) ℓ.succ = z 0 := by simp [Function.comp, sw_apply_succ]
      simp only [h0, h1, hP]
      by_cases h : z 0 ≠ z ℓ.succ
      · have h' : z ℓ.succ ≠ z 0 := fun e => h e.symm
        simp [h, h']
      · have h' : ¬ z ℓ.succ ≠ z 0 := fun e => h (fun e' => e e'.symm)
        simp [h, h']
    rw [hFs]
    by_cases hc : z 0 ≠ z ℓ.succ
    · by_cases hPz : P z
      · simp only [hc, hPz, ne_eq, not_false_eq_true, and_self, ite_true, hF]
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real]
        have hs := hσ.abs_le ℓ z
        rw [Real.norm_eq_abs]
        have a0 := norm_nonneg (v z)
        have b0 := norm_nonneg (v (z ∘ sw ℓ))
        have : |σ ℓ z| * ‖v (z ∘ sw ℓ)‖ ≤ ‖v (z ∘ sw ℓ)‖ := by
          calc _ ≤ 1 * ‖v (z ∘ sw ℓ)‖ := by gcongr
            _ = _ := one_mul _
        nlinarith [sq_nonneg (‖v z‖ - ‖v (z ∘ sw ℓ)‖), mul_le_mul_of_nonneg_left this a0]
      · have := hz z hc hPz
        simp only [hc, hPz, ne_eq, not_false_eq_true, true_and, ite_true, hF]
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real]
        have e0 : ‖v z‖ * (|σ ℓ z| * ‖v (z ∘ sw ℓ)‖) = 0 := by
          calc ‖v z‖ * (|σ ℓ z| * ‖v (z ∘ sw ℓ)‖) = |σ ℓ z| * (‖v z‖ * ‖v (z ∘ sw ℓ)‖) := by ring
            _ = 0 := by rw [this]; ring
        rw [Real.norm_eq_abs, e0]; simp
    · simp [hc, hF]
  calc ‖∑ z, (starRingEnd ℂ) (v z) * (hopM σ ℓ *ᵥ v.ofLp) z‖
      ≤ ∑ z, ‖(starRingEnd ℂ) (v z) * (hopM σ ℓ *ᵥ v.ofLp) z‖ := norm_sum_le _ _
    _ ≤ ∑ z, (F z + F (swC ℓ z)) / 2 := Finset.sum_le_sum fun z _ => hterm z
    _ = ∑ z, F z := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hFsw]; ring

end hop


/-! ### the Hamiltonian: Hermiticity, action, quadratic form -/

section ham
variable {p : ℕ} {σ : Fin p → Cfg p → ℝ}

lemma starH_mulVec (hσ : SignOK σ) (v : Cfg p → ℂ) (z : Cfg p) :
    (starH σ *ᵥ v) z = (dg p z : ℂ) * v z
      - ∑ ℓ : Fin p, (tco p ℓ : ℂ) * (if z 0 ≠ z ℓ.succ then (σ ℓ z : ℂ) * v (z ∘ sw ℓ) else 0) := by
  unfold starH
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.sum_mulVec, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, hop_mulVec hσ, smul_eq_mul]

lemma starH_herm (hσ : SignOK σ) : (starH σ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext z z'
  have hent : ∀ ℓ z z', hopM σ ℓ z z' = if z' 0 ≠ z' ℓ.succ ∧ z = z' ∘ sw ℓ then (σ ℓ z' : ℂ) else 0 :=
    fun _ _ _ => rfl
  have hh : ∀ ℓ z z', star (hopM σ ℓ z' z) = hopM σ ℓ z z' := by
    intro ℓ z z'
    rw [hent, hent]
    by_cases h : z 0 ≠ z ℓ.succ ∧ z' = z ∘ sw ℓ
    · obtain ⟨h1, h2⟩ := h
      have h3 : z' 0 ≠ z' ℓ.succ := by
        rw [h2]; simp [Function.comp, sw_apply_zero, sw_apply_succ]; exact fun e => h1 e.symm
      have h4 : z = z' ∘ sw ℓ := by rw [h2, comp_sw_sw]
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h3, h4⟩, h2, hσ.symm]; simp
    · rw [ite_eq_right h]
      have : ¬ (z' 0 ≠ z' ℓ.succ ∧ z = z' ∘ sw ℓ) := by
        rintro ⟨h1, h2⟩
        apply h
        refine ⟨?_, ?_⟩
        · rw [h2]; simp [Function.comp, sw_apply_zero, sw_apply_succ]; exact fun e => h1 e.symm
        · rw [h2, comp_sw_sw]
      rw [ite_eq_right this]; simp
  rw [Matrix.conjTranspose_apply]
  unfold starH
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, star_sub,
    star_sum, star_mul', smul_eq_mul]
  congr 1
  · by_cases h : z' = z
    · subst h; simp
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hh]; simp

lemma inner_starH (hσ : SignOK σ) (v : EuclideanSpace ℂ (Cfg p)) :
    inner ℂ v (Matrix.toEuclideanLin (starH σ) v)
      = ∑ z, ((dg p z * ‖v z‖ ^ 2 : ℝ) : ℂ)
        - ∑ ℓ : Fin p, (tco p ℓ : ℂ) * inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v) := by
  rw [inner_toEuclideanLin]
  simp only [inner_toEuclideanLin, starH_mulVec hσ, hop_mulVec hσ]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    have : (starRingEnd ℂ) (v z) * v z = ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    push_cast at this ⊢
    rw [← this]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun z _ => by ring

lemma qf_starH (hσ : SignOK σ) (v : EuclideanSpace ℂ (Cfg p)) :
    qf (starH σ) v = ∑ z, dg p z * ‖v z‖ ^ 2
      - ∑ ℓ : Fin p, tco p ℓ * (inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v)).re := by
  unfold qf
  rw [inner_starH hσ]
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.re_sum, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]

end ham

/-! ### coefficient and diagonal bounds -/

section coef
variable {p : ℕ}

lemma one_le_dco (ℓ : Fin p) : 1 ≤ dco p ℓ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Fin.pos ℓ
  unfold dco; split_ifs
  · linarith
  · exact le_rfl

lemma tco_le_one (ℓ : Fin p) : tco p ℓ ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Fin.pos ℓ
  unfold tco; split_ifs
  · exact le_rfl
  · have : 0 ≤ ((ℓ.val : ℝ) + 1) / (2 * p) := by positivity
    linarith

lemma tco_nonneg (ℓ : Fin p) : 0 ≤ tco p ℓ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Fin.pos ℓ
  have hl : (ℓ.val : ℝ) + 1 ≤ p := by exact_mod_cast ℓ.isLt
  unfold tco; split_ifs
  · norm_num
  · have : ((ℓ.val : ℝ) + 1) / (2 * p) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith

lemma sum_tco_le : ∑ ℓ : Fin p, tco p ℓ ≤ p := by
  calc ∑ ℓ : Fin p, tco p ℓ ≤ ∑ _ℓ : Fin p, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => tco_le_one ℓ
    _ = p := by simp

lemma sum_tco_sq_le : ∑ ℓ : Fin p, tco p ℓ ^ 2 ≤ p := by
  calc ∑ ℓ : Fin p, tco p ℓ ^ 2 ≤ ∑ _ℓ : Fin p, (1 : ℝ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := tco_nonneg ℓ; have := tco_le_one ℓ; nlinarith
    _ = p := by simp

lemma sum_dco (hp : 1 ≤ p) : ∑ ℓ : Fin p, dco p ℓ = 8 * p + p - 1 := by
  have h : ∀ ℓ : Fin p, dco p ℓ = 1 + (if ℓ = ⟨0, hp⟩ then 8 * (p : ℝ) - 1 else 0) := by
    intro ℓ
    unfold dco
    have : ℓ.val = 0 ↔ ℓ = ⟨0, hp⟩ := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    by_cases h0 : ℓ.val = 0
    · rw [ite_eq_left h0, ite_eq_left (this.mp h0)]; ring
    · rw [ite_eq_right h0, ite_eq_right (fun e => h0 (this.mpr e))]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp; ring

lemma occ_nonneg (z : Cfg p) (i : Fin (p + 1)) : 0 ≤ occ z i := by
  unfold occ; split_ifs <;> norm_num

lemma occ_le_one (z : Cfg p) (i : Fin (p + 1)) : occ z i ≤ 1 := by
  unfold occ; split_ifs <;> norm_num

lemma Qn_le (z : Cfg p) : (Qn z : ℝ) ≤ p + 1 := by
  have : Qn z ≤ p + 1 := by
    unfold Qn
    calc _ ≤ (Finset.univ : Finset (Fin (p + 1))).card := Finset.card_filter_le _ _
      _ = p + 1 := by simp
  exact_mod_cast this

lemma Qn_comp_sw (ℓ : Fin p) (z : Cfg p) : Qn (z ∘ sw ℓ) = Qn z := by
  unfold Qn
  exact Finset.card_equiv (sw ℓ) (by intro i; simp)

lemma dg_ge_of_ne {z : Cfg p} (h : Qn z ≠ 1) : (p : ℝ) + 1 ≤ dg p z := by
  unfold dg
  have h1 : 1 ≤ ((Qn z : ℝ) - 1) ^ 2 := by
    rcases Nat.lt_or_ge (Qn z) 1 with h0 | h0
    · have : Qn z = 0 := by omega
      rw [this]; norm_num
    · have h2 : 2 ≤ Qn z := by omega
      have : (2 : ℝ) ≤ Qn z := by exact_mod_cast h2
      nlinarith
  have h2 : 0 ≤ ∑ ℓ : Fin p, dco p ℓ * occ z ℓ.succ :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (by linarith [one_le_dco ℓ]) (occ_nonneg _ _)
  have hp : (0 : ℝ) ≤ p := by positivity
  nlinarith

lemma dg_ge_of_hub {z : Cfg p} (h : Qn z = 1) (h0 : z 0 = false) : 1 ≤ dg p z := by
  unfold dg
  have hq : (Qn z : ℝ) = 1 := by exact_mod_cast h
  have hs : ∑ ℓ : Fin p, occ z ℓ.succ = 1 := by
    have := Qn_eq_sum z
    rw [Fin.sum_univ_succ, hq] at this
    have h00 : occ z 0 = 0 := by simp [occ, h0]
    linarith
  have : ∑ ℓ : Fin p, occ z ℓ.succ ≤ ∑ ℓ : Fin p, dco p ℓ * occ z ℓ.succ :=
    Finset.sum_le_sum fun ℓ _ => by
      have := one_le_dco ℓ; have := occ_nonneg z ℓ.succ; nlinarith
  rw [hq]; nlinarith

lemma dg_le (hp : 1 ≤ p) (z : Cfg p) : dg p z ≤ (p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1) := by
  unfold dg
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq := Qn_le z
  have hq0 : (0 : ℝ) ≤ Qn z := by positivity
  have h1 : ((Qn z : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  have h2 : ∑ ℓ : Fin p, dco p ℓ * occ z ℓ.succ ≤ 8 * p + p - 1 := by
    rw [← sum_dco hp]
    exact Finset.sum_le_sum fun ℓ _ => by
      have := one_le_dco ℓ; have := occ_le_one z ℓ.succ; have := occ_nonneg z ℓ.succ; nlinarith
  nlinarith

end coef

/-! ### quadratic-form bounds -/

section bounds
variable {p : ℕ} {σ : Fin p → Cfg p → ℝ}

/-- the configuration with the single excitation on the hub -/
def e0 {p : ℕ} : Cfg p := fun k => decide (k = 0)
/-- the configuration with the single excitation on leaf `ℓ` -/
def eL {p : ℕ} (ℓ : Fin p) : Cfg p := fun k => decide (k = ℓ.succ)

lemma Qn_one_hub {z : Cfg p} (h : Qn z = 1) (h0 : z 0 = true) : z = e0 := by
  unfold Qn at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have h0' : (0 : Fin (p + 1)) ∈ Finset.univ.filter (fun i => z i = true) := by simp [h0]
  rw [ha, Finset.mem_singleton] at h0'
  subst h0'
  funext k
  have := congrArg (fun s => k ∈ s) ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  unfold e0
  by_cases hk : k = 0
  · simp [hk, h0]
  · have : ¬ z k = true := fun e => hk (this.mp e)
    simp [hk]; simpa using this

lemma norm_sq_eq_sum (v : EuclideanSpace ℂ (Cfg p)) : ‖v‖ ^ 2 = ∑ z, ‖v z‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

theorem qf_upper (hσ : SignOK σ) (hp : 1 ≤ p) (v : EuclideanSpace ℂ (Cfg p)) :
    qf (starH σ) v ≤ ((p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1) + p) * ‖v‖ ^ 2 := by
  rw [qf_starH hσ]
  have hop : ∀ ℓ : Fin p, ‖inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v)‖ ≤ ‖v‖ ^ 2 := by
    intro ℓ
    have := hop_inner_le hσ ℓ v (fun _ => True) (fun _ => Iff.rfl) (fun z _ h => absurd trivial h)
    refine this.trans ?_
    rw [norm_sq_eq_sum]
    exact Finset.sum_le_sum fun z _ => by split_ifs <;> simp
  have h1 : ∑ z, dg p z * ‖v z‖ ^ 2 ≤ ((p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1)) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (dg_le hp z) (sq_nonneg _)
  have h2 : - ∑ ℓ : Fin p, tco p ℓ * (inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v)).re
      ≤ p * ‖v‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ ℓ : Fin p, -(tco p ℓ * (inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v)).re)
        ≤ ∑ ℓ : Fin p, tco p ℓ * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have h := hop ℓ
          have hre := Complex.abs_re_le_norm (inner ℂ v (Matrix.toEuclideanLin (hopM σ ℓ) v))
          have := tco_nonneg ℓ
          nlinarith [abs_le.mp (hre.trans h)]
      _ = (∑ ℓ : Fin p, tco p ℓ) * ‖v‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ p * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right sum_tco_le (sq_nonneg _)
  nlinarith

theorem qf_lower (hσ : SignOK σ) (w : EuclideanSpace ℂ (Cfg p)) (hw : w e0 = 0) :
    1 * ‖w‖ ^ 2 ≤ qf (starH σ) w := by
  rw [qf_starH hσ]
  -- amplitude vanishes on the hub configuration
  have hz0 : ∀ z : Cfg p, Qn z = 1 → z 0 = true → w z = 0 := by
    intro z h1 h2; rw [Qn_one_hub h1 h2]; exact hw
  set G : Fin p → Cfg p → ℝ := fun ℓ z =>
    if z 0 ≠ z ℓ.succ ∧ Qn z ≠ 1 then ‖w z‖ ^ 2 else 0 with hG
  have hop : ∀ ℓ : Fin p, ‖inner ℂ w (Matrix.toEuclideanLin (hopM σ ℓ) w)‖ ≤ ∑ z, G ℓ z := by
    intro ℓ
    refine hop_inner_le hσ ℓ w (fun z => Qn z ≠ 1) (fun z => by rw [Qn_comp_sw]) ?_
    intro z hc hP
    have hq : Qn z = 1 := not_not.mp hP
    by_cases h0 : z 0 = true
    · rw [hz0 z hq h0]; simp
    · have h0' : z 0 = false := by simpa using h0
      have hl : z ℓ.succ = true := by
        cases hh : z ℓ.succ
        · exact absurd (by rw [h0', hh]) hc
        · rfl
      have : (z ∘ sw ℓ) 0 = true := by simp [Function.comp, sw_apply_zero, hl]
      rw [hz0 _ (by rw [Qn_comp_sw]; exact hq) this]; simp
  have h2 : ∑ ℓ : Fin p, tco p ℓ * (inner ℂ w (Matrix.toEuclideanLin (hopM σ ℓ) w)).re
      ≤ ∑ z, (if Qn z ≠ 1 then (p : ℝ) * ‖w z‖ ^ 2 else 0) := by
    calc ∑ ℓ : Fin p, tco p ℓ * (inner ℂ w (Matrix.toEuclideanLin (hopM σ ℓ) w)).re
        ≤ ∑ ℓ : Fin p, tco p ℓ * ∑ z, G ℓ z := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hre := Complex.re_le_norm (inner ℂ w (Matrix.toEuclideanLin (hopM σ ℓ) w))
          exact mul_le_mul_of_nonneg_left (hre.trans (hop ℓ)) (tco_nonneg ℓ)
      _ = ∑ z, ∑ ℓ : Fin p, tco p ℓ * G ℓ z := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ z, (if Qn z ≠ 1 then (p : ℝ) * ‖w z‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hq : Qn z = 1
          · have : ∀ ℓ : Fin p, G ℓ z = 0 := by intro ℓ; simp [hG, hq]
            simp [this, hq]
          · simp only [hq, ne_eq, not_false_eq_true, ite_true]
            calc ∑ ℓ : Fin p, tco p ℓ * G ℓ z ≤ ∑ ℓ : Fin p, tco p ℓ * ‖w z‖ ^ 2 := by
                  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (tco_nonneg ℓ)
                  simp only [hG]; split_ifs <;> simp
              _ = (∑ ℓ : Fin p, tco p ℓ) * ‖w z‖ ^ 2 := by rw [Finset.sum_mul]
              _ ≤ p * ‖w z‖ ^ 2 := mul_le_mul_of_nonneg_right sum_tco_le (sq_nonneg _)
  have h3 : ∑ z, ‖w z‖ ^ 2 ≤ ∑ z, (dg p z * ‖w z‖ ^ 2 - (if Qn z ≠ 1 then (p : ℝ) * ‖w z‖ ^ 2 else 0)) := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hq : Qn z = 1
    · by_cases h0 : z 0 = true
      · rw [hz0 z hq h0]; simp
      · have := dg_ge_of_hub hq (by simpa using h0)
        simp only [hq, ne_eq, not_true_eq_false, ite_false, sub_zero]
        nlinarith [sq_nonneg ‖w z‖]
    · have := dg_ge_of_ne hq
      simp only [hq, ne_eq, not_false_eq_true, ite_true]
      nlinarith [sq_nonneg ‖w z‖]
  rw [one_mul, norm_sq_eq_sum]
  have h4 : ∑ z, (dg p z * ‖w z‖ ^ 2 - (if Qn z ≠ 1 then (p : ℝ) * ‖w z‖ ^ 2 else 0))
      = ∑ z, dg p z * ‖w z‖ ^ 2 - ∑ z, (if Qn z ≠ 1 then (p : ℝ) * ‖w z‖ ^ 2 else 0) :=
    Finset.sum_sub_distrib _ _
  linarith

end bounds

/-! ### the one-excitation ground vector -/

section vec
variable {p : ℕ} {σ : Fin p → Cfg p → ℝ}

lemma e0_zero : (e0 : Cfg p) 0 = true := by simp [e0]
lemma e0_succ (k : Fin p) : (e0 : Cfg p) k.succ = false := by simp [e0, Fin.succ_ne_zero]
lemma eL_zero (ℓ : Fin p) : eL ℓ 0 = false := by simp [eL, (Fin.succ_ne_zero ℓ).symm]
lemma eL_succ (ℓ j : Fin p) : eL ℓ j.succ = decide (ℓ = j) := by simp [eL, Fin.succ_inj, eq_comm]

lemma e0_ne_eL (ℓ : Fin p) : (e0 : Cfg p) ≠ eL ℓ := by
  intro h; have := congrFun h 0; rw [e0_zero, eL_zero] at this; exact Bool.noConfusion this

lemma eL_inj {ℓ k : Fin p} (h : eL ℓ = (eL k : Cfg p)) : ℓ = k := by
  have := congrFun h k.succ
  rw [eL_succ, eL_succ] at this
  simpa using this

lemma e0_comp_sw (ℓ : Fin p) : (e0 : Cfg p) ∘ sw ℓ = eL ℓ := by
  funext k
  simp only [Function.comp, e0, eL]
  have : sw ℓ k = 0 ↔ k = ℓ.succ := by
    unfold sw
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp [this]

lemma eL_comp_sw (ℓ : Fin p) : (eL ℓ : Cfg p) ∘ sw ℓ = e0 := by
  have : ((e0 : Cfg p) ∘ sw ℓ) ∘ sw ℓ = eL ℓ ∘ sw ℓ := by rw [e0_comp_sw]
  rw [comp_sw_sw] at this
  exact this.symm

lemma Qn_e0 : Qn (e0 : Cfg p) = 1 := by
  unfold Qn
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext k; simp [e0]

lemma Qn_eL (ℓ : Fin p) : Qn (eL ℓ : Cfg p) = 1 := by
  unfold Qn
  rw [Finset.card_eq_one]
  refine ⟨ℓ.succ, ?_⟩
  ext k; simp [eL]

lemma Qn_one_cases {z : Cfg p} (h : Qn z = 1) : z = e0 ∨ ∃ k, z = eL k := by
  by_cases h0 : z 0 = true
  · exact Or.inl (Qn_one_hub h h0)
  · right
    unfold Qn at h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hmem : a ∈ Finset.univ.filter (fun i => z i = true) := by rw [ha]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have ha0 : a ≠ 0 := fun e => h0 (e ▸ hmem)
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr ha0
    refine ⟨k, ?_⟩
    funext j
    have := congrArg (fun s => j ∈ s) ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    rw [eL]
    by_cases hj : j = k.succ
    · rw [hj]; simp; rw [hk]; exact hmem
    · have : ¬ z j = true := fun e => hj (by rw [this.mp e, hk])
      simp [hj]; simpa using this

lemma dg_e0 : dg p (e0 : Cfg p) = 0 := by
  unfold dg
  rw [Qn_e0]
  simp [occ, e0_succ]

lemma dg_eL (ℓ : Fin p) : dg p (eL ℓ : Cfg p) = dco p ℓ := by
  unfold dg
  rw [Qn_eL]
  simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]
  rw [Finset.sum_eq_single ℓ]
  · simp [occ, eL_succ]
  · intro j _ hj; simp [occ, eL_succ, Ne.symm hj]
  · simp

/-- coefficients `c_ℓ = t_ℓ/(d_ℓ + x)` -/
noncomputable def cco (p : ℕ) (x : ℝ) (ℓ : Fin p) : ℝ := tco p ℓ / (dco p ℓ + x)

/-- the unnormalised one-excitation vector `|z_0⟩ + Σ c_ℓ |z_ℓ⟩` -/
noncomputable def gf (p : ℕ) (x : ℝ) : Cfg p → ℂ :=
  Pi.single e0 1 + ∑ ℓ : Fin p, Pi.single (eL ℓ) ((cco p x ℓ : ℝ) : ℂ)

lemma gf_e0 (x : ℝ) : gf p x e0 = 1 := by
  unfold gf
  simp only [Pi.add_apply, Finset.sum_apply, Pi.single_eq_same]
  have : ∀ ℓ : Fin p, (Pi.single (eL ℓ) ((cco p x ℓ : ℝ) : ℂ) : Cfg p → ℂ) e0 = 0 := by
    intro ℓ; exact Pi.single_eq_of_ne (e0_ne_eL ℓ) _
  simp [this]

lemma gf_eL (x : ℝ) (k : Fin p) : gf p x (eL k) = (cco p x k : ℂ) := by
  unfold gf
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [Pi.single_eq_of_ne (e0_ne_eL k).symm, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    exact Pi.single_eq_of_ne (fun h => hj (eL_inj h).symm) _
  · simp

lemma gf_zero_of {x : ℝ} {z : Cfg p} (h : Qn z ≠ 1) : gf p x z = 0 := by
  unfold gf
  simp only [Pi.add_apply, Finset.sum_apply]
  have h0 : z ≠ e0 := fun e => h (by rw [e]; exact Qn_e0)
  rw [Pi.single_eq_of_ne h0]
  have : ∀ ℓ : Fin p, (Pi.single (eL ℓ) ((cco p x ℓ : ℝ) : ℂ) : Cfg p → ℂ) z = 0 := by
    intro ℓ; exact Pi.single_eq_of_ne (fun e => h (by rw [e]; exact Qn_eL ℓ)) _
  simp [this]

/-- eigen-equation, given the secular equation `x = Σ t_ℓ²/(d_ℓ+x)`. -/
lemma starH_gf (hσ : SignOK σ) {x : ℝ} (hx : 0 < x)
    (hsec : x = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x)) :
    starH σ *ᵥ gf p x = ((-x : ℝ) : ℂ) • gf p x := by
  funext z
  rw [starH_mulVec hσ, Pi.smul_apply, smul_eq_mul]
  by_cases hq : Qn z = 1
  · rcases Qn_one_cases hq with rfl | ⟨k, rfl⟩
    · -- hub configuration
      have hs : ∀ ℓ : Fin p, ((if (e0 : Cfg p) 0 ≠ (e0 : Cfg p) ℓ.succ then (σ ℓ e0 : ℂ) * gf p x (e0 ∘ sw ℓ) else 0))
          = ((cco p x ℓ : ℝ) : ℂ) := by
        intro ℓ
        have hc : (e0 : Cfg p) 0 ≠ (e0 : Cfg p) ℓ.succ := by rw [e0_zero, e0_succ]; simp
        rw [ite_eq_left hc, hσ.one ℓ e0 Qn_e0 hc, e0_comp_sw, gf_eL]; simp
      simp only [hs, dg_e0, gf_e0]
      have hr : ∑ ℓ : Fin p, tco p ℓ * cco p x ℓ = x := by
        calc ∑ ℓ : Fin p, tco p ℓ * cco p x ℓ = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) :=
              Finset.sum_congr rfl fun ℓ _ => by unfold cco; ring
          _ = x := hsec.symm
      have hC : ∑ ℓ : Fin p, (tco p ℓ : ℂ) * ((cco p x ℓ : ℝ) : ℂ) = (x : ℂ) := by
        exact_mod_cast hr
      rw [hC]; push_cast; ring
    · -- leaf configuration
      have hd : 0 < dco p k + x := by linarith [one_le_dco k]
      rw [dg_eL, gf_eL]
      have hsum : ∑ ℓ : Fin p, (tco p ℓ : ℂ) *
          (if (eL k : Cfg p) 0 ≠ (eL k : Cfg p) ℓ.succ then (σ ℓ (eL k) : ℂ) * gf p x (eL k ∘ sw ℓ) else 0)
          = (tco p k : ℂ) := by
        rw [Finset.sum_eq_single k]
        · have hc : (eL k : Cfg p) 0 ≠ (eL k : Cfg p) k.succ := by
            rw [eL_zero, eL_succ]; simp
          rw [ite_eq_left hc, hσ.one k (eL k) (Qn_eL k) hc, eL_comp_sw, gf_e0]; simp
        · intro ℓ _ hℓ
          have hc : ¬ ((eL k : Cfg p) 0 ≠ (eL k : Cfg p) ℓ.succ) := by
            rw [eL_zero, eL_succ]; simp [Ne.symm hℓ]
          rw [ite_eq_right hc]; simp
        · simp
      rw [hsum]
      have hk : dco p k * cco p x k - tco p k = -x * cco p x k := by
        unfold cco; field_simp; ring
      have := congrArg (fun r : ℝ => (r : ℂ)) hk
      push_cast at this ⊢
      linear_combination this
  · have h1 : gf p x z = 0 := gf_zero_of hq
    have h2 : ∀ ℓ : Fin p, gf p x (z ∘ sw ℓ) = 0 := fun ℓ =>
      gf_zero_of (by rw [Qn_comp_sw]; exact hq)
    simp [h1, h2]

end vec

/-! ### secular equation -/

section secular
variable {p : ℕ}

lemma tco_pos (ℓ : Fin p) : 0 < tco p ℓ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Fin.pos ℓ
  have hl : (ℓ.val : ℝ) + 1 ≤ p := by exact_mod_cast ℓ.isLt
  unfold tco; split_ifs
  · norm_num
  · have : ((ℓ.val : ℝ) + 1) / (2 * p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

theorem exists_secular (hp : 1 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ x ≤ Real.sqrt p ∧ x = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) := by
  set s := Real.sqrt p with hs
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs2 : s ^ 2 = p := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hp'
  set f : ℝ → ℝ := fun y => y - ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + y) with hf
  have hcont : ContinuousOn f (Set.Icc 0 s) := by
    have hsum : ContinuousOn (fun y : ℝ => ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + y)) (Set.Icc 0 s) := by
      refine continuousOn_finsetSum Finset.univ fun ℓ _ => ?_
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun y hy => ?_
      have := one_le_dco ℓ
      have := hy.1
      exact (by linarith : (0:ℝ) < dco p ℓ + y).ne'
    exact continuousOn_id.sub hsum
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hf0 : f 0 < 0 := by
    simp only [hf, zero_sub, add_zero]
    rw [neg_lt_zero]
    refine Finset.sum_pos (fun ℓ _ => ?_) hne
    have := one_le_dco ℓ
    have := tco_pos ℓ
    positivity
  have hfs : 0 ≤ f s := by
    simp only [hf]
    have h1 : ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + s) ≤ ∑ ℓ : Fin p, tco p ℓ ^ 2 / (1 + s) :=
      Finset.sum_le_sum fun ℓ _ => by
        have := one_le_dco ℓ
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    have h2 : ∑ ℓ : Fin p, tco p ℓ ^ 2 / (1 + s) = (∑ ℓ : Fin p, tco p ℓ ^ 2) / (1 + s) := by
      rw [Finset.sum_div]
    have h3 : (∑ ℓ : Fin p, tco p ℓ ^ 2) / (1 + s) ≤ s := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sum_tco_sq_le (p := p)]
    linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ s) hcont
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f s) from ⟨hf0.le, hfs⟩)
  refine ⟨x, ?_, hx.2, ?_⟩
  · rcases hx.1.eq_or_lt with h | h
    · rw [← h] at hfx; linarith
    · exact h
  · have : x - ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) = 0 := hfx
    linarith

end secular

/-! ### compression to a sector -/

section sector
variable {Z : Type*} [Fintype Z] [DecidableEq Z] (Q : Z → Prop) [DecidablePred Q]

omit [DecidableEq Z] in
lemma sum_sub_eq {M : Type*} [AddCommMonoid M] (F : {z // Q z} → M) :
    ∑ s, F s = ∑ z, (if h : Q z then F ⟨z, h⟩ else 0) := by
  set F' : Z → M := fun z => if h : Q z then F ⟨z, h⟩ else 0 with hF'
  have h1 : ∀ s : {z // Q z}, F s = F' s.val := fun s => by simp [hF', s.2]
  simp only [h1]
  rw [← Finset.sum_subtype (Finset.univ.filter Q) (by simp) F']
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : Q z <;> simp [hF', h]

/-- extension by zero -/
def extV (v : EuclideanSpace ℂ {z // Q z}) : EuclideanSpace ℂ Z :=
  WithLp.toLp 2 (fun z => if h : Q z then v ⟨z, h⟩ else 0)

omit [Fintype Z] [DecidableEq Z] in
lemma extV_apply (v : EuclideanSpace ℂ {z // Q z}) (s : {z // Q z}) : extV Q v s.val = v s := by
  simp [extV, s.2]

omit [Fintype Z] [DecidableEq Z] in
lemma extV_apply_not (v : EuclideanSpace ℂ {z // Q z}) {z : Z} (h : ¬ Q z) : extV Q v z = 0 := by
  simp [extV, h]

omit [DecidableEq Z] in
lemma extV_inner (v w : EuclideanSpace ℂ {z // Q z}) :
    inner ℂ (extV Q v) (extV Q w) = inner ℂ v w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [sum_sub_eq Q (fun s => w.ofLp s * star (v.ofLp s))]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : Q z
  · simp [extV, h]
  · simp [extV, h]

omit [DecidableEq Z] in
lemma extV_norm (v : EuclideanSpace ℂ {z // Q z}) : ‖extV Q v‖ = ‖v‖ := by
  have h := extV_inner Q v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖extV Q v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (extV Q v), norm_nonneg v]

omit [DecidableEq Z] in
lemma submatrix_mulVec (H : Matrix Z Z ℂ) (w : EuclideanSpace ℂ {z // Q z}) (s : {z // Q z}) :
    ((H.submatrix Subtype.val Subtype.val) *ᵥ w.ofLp) s = (H *ᵥ (extV Q w).ofLp) s.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [sum_sub_eq Q (fun t => H s.val t.val * w.ofLp t)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : Q z
  · simp [extV, h]
  · simp [extV, h]

lemma compress_inner (H : Matrix Z Z ℂ) (v w : EuclideanSpace ℂ {z // Q z}) :
    inner ℂ (extV Q v) (Matrix.toEuclideanLin H (extV Q w))
      = inner ℂ v (Matrix.toEuclideanLin (H.submatrix Subtype.val Subtype.val) w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Matrix.toLpLin_apply]
  rw [sum_sub_eq Q (fun x => (H.submatrix Subtype.val Subtype.val *ᵥ w.ofLp) x * star (v.ofLp x))]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : Q z
  · simp only [h, dite_true]
    rw [submatrix_mulVec Q H w ⟨z, h⟩]
    simp [extV, h]
  · simp [extV, h]

end sector

/-! ### spectral data of the star Hamiltonian -/

section final
variable {p : ℕ} {σ : Fin p → Cfg p → ℝ}

/-- ground vector and the gap-above-1 property on its orthogonal complement -/
theorem star_ground_data (hσ : SignOK σ) (hp : 1 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ x ≤ Real.sqrt p ∧ x = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) ∧
      ∃ g : EuclideanSpace ℂ (Cfg p), g = WithLp.toLp 2 (gf p x) ∧ g ≠ 0 ∧
      g e0 = 1 ∧ (∀ z, Qn z ≠ 1 → g z = 0) ∧
      Matrix.toEuclideanLin (starH σ) g = ((-x : ℝ) : ℂ) • g ∧
      ∀ v : EuclideanSpace ℂ (Cfg p), inner ℂ g v = 0 → 1 * ‖v‖ ^ 2 ≤ qf (starH σ) v := by
  obtain ⟨x, hx0, hxs, hsec⟩ := exists_secular (p := p) hp
  set g : EuclideanSpace ℂ (Cfg p) := WithLp.toLp 2 (gf p x) with hg
  have hge : g e0 = 1 := by simp [hg, gf_e0]
  have hHg : Matrix.toEuclideanLin (starH σ) g = ((-x : ℝ) : ℂ) • g := by
    ext z
    rw [toEuclideanLin_apply']
    have := congrFun (starH_gf hσ hx0 hsec) z
    simpa [hg] using this
  refine ⟨x, hx0, hxs, hsec, g, rfl, ?_, hge, fun z hz => by simp [hg, gf_zero_of hz], hHg, ?_⟩
  · intro h; have := congrArg (fun w : EuclideanSpace ℂ (Cfg p) => w e0) h; simp [hge] at this
  · exact lowbound_of_coord (starH_herm hσ) e0 hge hHg (by linarith)
      (fun w hw => qf_lower hσ w hw)

end final

section settingbounds
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma Setting_Emax_le [Nontrivial Z] (P : Setting Z) {B : ℝ}
    (h : ∀ v : EuclideanSpace ℂ Z, qf P.H v ≤ B * ‖v‖ ^ 2) : P.Emax ≤ B := by
  unfold Setting.Emax
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hq : qf P.H (P.b i) = P.lam i := by
    unfold qf
    rw [P.toEuclideanLin_b i, inner_smul_right, inner_self_eq_norm_sq_to_K, P.b.orthonormal.1 i]
    simp
  have := h (P.b i)
  rw [hq, P.b.orthonormal.1 i] at this
  simpa using this

end settingbounds

section main
variable {p : ℕ} {σ : Fin p → Cfg p → ℝ}

instance : Nontrivial (Cfg p) := inferInstance

/-- **Spectral bounds for the star family** (full `2^{p+1}`-dimensional space, `p ≥ 2` i.e.
`n ≥ 3`): the Hamiltonian has a unique ground state (a `Setting`), `E0 = -x` where `x ∈ (0,√p]`
solves the secular equation `x = Σ t_ℓ²/(d_ℓ + x)` with eigenvector `|z_0⟩ + Σ t_ℓ/(d_ℓ+x) |z_ℓ⟩`,
`E1 ≥ 1`, `Δ ≥ 1`, and `W ≤ (p+1)p² + D + 2p - 1 + √p ≤ 8p³` with `D = 8p`. -/
theorem star_spectral_bounds (hσ : SignOK σ) (hp : 2 ≤ p) :
    (∃ P : Setting (Cfg p), P.H = starH σ) ∧
    ∀ P : Setting (Cfg p), P.H = starH σ →
      ∃ x : ℝ, 0 < x ∧ x ≤ Real.sqrt p ∧ x = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) ∧
       P.E0 = -x ∧
       Matrix.toEuclideanLin P.H (WithLp.toLp 2 (gf p x))
         = ((-x : ℝ) : ℂ) • (WithLp.toLp 2 (gf p x) : EuclideanSpace ℂ (Cfg p)) ∧
       (P.E0 < 0 ∧ -Real.sqrt p ≤ P.E0 ∧ 1 ≤ P.E1 ∧ 1 ≤ P.gap ∧
       P.width ≤ (p + 1) * (p : ℝ) ^ 2 + 8 * p + 2 * p - 1 + Real.sqrt p ∧
       P.width ≤ 8 * (p : ℝ) ^ 3) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨x, hx0, hxs, hsec, g, hgdef, hg0, hge, hgsupp, hHg, hlow⟩ := star_ground_data hσ hp1
  constructor
  · exact exists_setting (starH_herm hσ) hg0 hHg (by linarith) hlow
  · intro P hP
    have hHg' : Matrix.toEuclideanLin P.H g = ((-x : ℝ) : ℂ) • g := by rw [hP]; exact hHg
    have hlow' : ∀ v : EuclideanSpace ℂ (Cfg p), inner ℂ g v = 0 → 1 * ‖v‖ ^ 2 ≤ qf P.H v := by
      intro v hv; rw [hP]; exact hlow v hv
    obtain ⟨hE0, hE1⟩ := setting_spec P hg0 hHg' (by linarith) hlow'
    have hEmax := Setting_Emax_le P (B := (p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1) + p)
      (fun v => by rw [hP]; exact qf_upper hσ hp1 v)
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hsq : Real.sqrt p ≤ p := by
      have : (1 : ℝ) ≤ p := by linarith
      calc Real.sqrt p ≤ Real.sqrt p * Real.sqrt p := by
            nlinarith [Real.sqrt_nonneg (p : ℝ), Real.one_le_sqrt.mpr this]
        _ = p := Real.mul_self_sqrt (by linarith)
    have hw : P.width = P.Emax - P.E0 := rfl
    have hgap : P.gap = P.E1 - P.E0 := rfl
    refine ⟨x, hx0, hxs, hsec, hE0, by rw [← hgdef]; exact hHg', ?_, ?_, hE1, by rw [hgap, hE0]; linarith, ?_, ?_⟩
    · rw [hE0]; linarith
    · rw [hE0]; linarith
    · rw [hw, hE0]; linarith
    · rw [hw, hE0]
      nlinarith [pow_pos (by linarith : (0:ℝ) < p) 2, pow_pos (by linarith : (0:ℝ) < p) 3]

/-- The `Q = 1` (one-excitation) sector: configurations with exactly one occupied site. -/
abbrev Sector (p : ℕ) := {z : Cfg p // Qn z = 1}

/-- The arrowhead block: `H_n` compressed to the one-excitation sector. -/
noncomputable def starBlock (σ : Fin p → Cfg p → ℝ) : Matrix (Sector p) (Sector p) ℂ :=
  (starH σ).submatrix Subtype.val Subtype.val

lemma sector_nontrivial (hp : 1 ≤ p) : Nontrivial (Sector p) := by
  refine ⟨⟨⟨e0, Qn_e0⟩, ⟨eL ⟨0, hp⟩, Qn_eL _⟩, ?_⟩⟩
  intro h
  exact e0_ne_eL ⟨0, hp⟩ (congrArg Subtype.val h)

lemma starBlock_herm (hσ : SignOK σ) : (starBlock σ).IsHermitian :=
  (starH_herm hσ).submatrix _

/-- **Spectral bounds in the one-excitation sector convention** (the `Setting` lives on the
`Q = 1` block, dimension `p+1`): same conclusions as `star_spectral_bounds`. -/
theorem star_sector_bounds [Nontrivial (Sector p)] (hσ : SignOK σ) (hp : 2 ≤ p) :
    (∃ P : Setting (Sector p), P.H = starBlock σ) ∧
    ∀ P : Setting (Sector p), P.H = starBlock σ →
      ∃ x : ℝ, 0 < x ∧ x ≤ Real.sqrt p ∧ x = ∑ ℓ : Fin p, tco p ℓ ^ 2 / (dco p ℓ + x) ∧
       P.E0 = -x ∧
       (P.E0 < 0 ∧ -Real.sqrt p ≤ P.E0 ∧ 1 ≤ P.E1 ∧ 1 ≤ P.gap ∧
       P.width ≤ (p + 1) * (p : ℝ) ^ 2 + 8 * p + 2 * p - 1 + Real.sqrt p ∧
       P.width ≤ 8 * (p : ℝ) ^ 3) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨x, hx0, hxs, hsec, g, hgdef, hg0, hge, hgsupp, hHg, hlow⟩ := star_ground_data hσ hp1
  set Q : Cfg p → Prop := fun z => Qn z = 1 with hQ
  -- sector ground vector
  set gs : EuclideanSpace ℂ (Sector p) := WithLp.toLp 2 (fun s => g s.val) with hgs
  have hext : extV Q gs = g := by
    ext z
    by_cases h : Qn z = 1
    · have := extV_apply Q gs ⟨z, h⟩
      simpa [hgs] using this
    · rw [extV_apply_not Q gs h, hgsupp z h]
  have hgs0 : gs ≠ 0 := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℂ (Sector p) => w ⟨e0, Qn_e0⟩) h
    simp [hgs, hge] at this
  have hHgs : Matrix.toEuclideanLin (starBlock σ) gs = ((-x : ℝ) : ℂ) • gs := by
    ext s
    rw [toEuclideanLin_apply']
    unfold starBlock
    rw [submatrix_mulVec Q (starH σ) gs s, hext]
    have := congrArg (fun w : EuclideanSpace ℂ (Cfg p) => w s.val) hHg
    rw [toEuclideanLin_apply'] at this
    simpa [hgs] using this
  have hqf : ∀ v : EuclideanSpace ℂ (Sector p), qf (starBlock σ) v = qf (starH σ) (extV Q v) := by
    intro v
    unfold qf starBlock
    rw [← compress_inner Q]
  have hlows : ∀ v : EuclideanSpace ℂ (Sector p), inner ℂ gs v = 0 →
      1 * ‖v‖ ^ 2 ≤ qf (starBlock σ) v := by
    intro v hv
    rw [hqf, ← extV_norm Q v]
    apply hlow
    rw [← hext, extV_inner]; exact hv
  have hups : ∀ v : EuclideanSpace ℂ (Sector p),
      qf (starBlock σ) v ≤ ((p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1) + p) * ‖v‖ ^ 2 := by
    intro v
    rw [hqf, ← extV_norm Q v]
    exact qf_upper hσ hp1 _
  constructor
  · exact exists_setting (starBlock_herm hσ) hgs0 hHgs (by linarith) hlows
  · intro P hP
    have hHg' : Matrix.toEuclideanLin P.H gs = ((-x : ℝ) : ℂ) • gs := by rw [hP]; exact hHgs
    have hlow' : ∀ v : EuclideanSpace ℂ (Sector p), inner ℂ gs v = 0 → 1 * ‖v‖ ^ 2 ≤ qf P.H v := by
      intro v hv; rw [hP]; exact hlows v hv
    obtain ⟨hE0, hE1⟩ := setting_spec P hgs0 hHg' (by linarith) hlow'
    have hEmax := Setting_Emax_le P (B := (p + 1) * (p : ℝ) ^ 2 + (8 * p + p - 1) + p)
      (fun v => by rw [hP]; exact hups v)
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hsq : Real.sqrt p ≤ p := by
      have : (1 : ℝ) ≤ p := by linarith
      calc Real.sqrt p ≤ Real.sqrt p * Real.sqrt p := by
            nlinarith [Real.sqrt_nonneg (p : ℝ), Real.one_le_sqrt.mpr this]
        _ = p := Real.mul_self_sqrt (by linarith)
    have hw : P.width = P.Emax - P.E0 := rfl
    have hgap : P.gap = P.E1 - P.E0 := rfl
    refine ⟨x, hx0, hxs, hsec, hE0, ?_, ?_, hE1, by rw [hgap, hE0]; linarith, ?_, ?_⟩
    · rw [hE0]; linarith
    · rw [hE0]; linarith
    · rw [hw, hE0]; linarith
    · rw [hw, hE0]
      nlinarith [pow_pos (by linarith : (0:ℝ) < p) 2, pow_pos (by linarith : (0:ℝ) < p) 3]


/-! ### the two sign conventions -/

/-- spin / hard-core-boson convention: no sign -/
theorem signOK_spin (p : ℕ) : SignOK (fun (_ : Fin p) (_ : Cfg p) => (1 : ℝ)) :=
  ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Jordan-Wigner sign of `a_0† a_ℓ + h.c.`: `(-1)^{# occupied sites strictly between hub and leaf}` -/
noncomputable def jwSign (p : ℕ) (ℓ : Fin p) (z : Cfg p) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin (p + 1) => 0 < k ∧ k < ℓ.succ ∧ z k = true).card

theorem signOK_jw (p : ℕ) : SignOK (jwSign p) := by
  refine ⟨fun ℓ z => by simp [jwSign], fun ℓ z => ?_, fun ℓ z hq hne => ?_⟩
  · unfold jwSign
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, h1, ?_⟩
      have hk0 : k ≠ 0 := ne_of_gt h0
      have hk1 : k ≠ ℓ.succ := ne_of_lt h1
      simpa [Function.comp, sw, Equiv.swap_apply_of_ne_of_ne hk0 hk1] using h2
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, h1, ?_⟩
      have hk0 : k ≠ 0 := ne_of_gt h0
      have hk1 : k ≠ ℓ.succ := ne_of_lt h1
      simpa [Function.comp, sw, Equiv.swap_apply_of_ne_of_ne hk0 hk1] using h2
  · unfold jwSign
    have : (Finset.univ.filter fun k : Fin (p + 1) => 0 < k ∧ k < ℓ.succ ∧ z k = true) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h0, h1, h2⟩
      rcases Qn_one_cases hq with rfl | ⟨j, rfl⟩
      · simp [e0] at h2
        exact absurd h2 (ne_of_gt h0)
      · simp [eL] at h2
        subst h2
        have : j = ℓ := by
          by_contra hjl
          apply hne
          simp [eL_zero, eL_succ, hjl]
        subst this
        exact lt_irrefl _ h1
    rw [this]; simp

end main

end StarModel
end ASQCI
