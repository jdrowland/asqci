import ASQCI.H2C.Basic
import ASQCI.H2.Trajectory

/-!
# H₂ chain: the reference Hamiltonian on the paired span

Identifies the zero-coupling Hamiltonian `H0 h = ∑_r locM r h` restricted to paired configurations with the
real two-level model of `H2Traj`.
* `ob`, `idx`, `toF`: dictionary between paired bit-vectors `b : Fin m → Bool` and `H2Traj.Cfg (Fin m)`
  (`false = B²`, `true = A²`); `toF_bijective`, `locOcc_zc`, `eq_of_locOcc`.
* `locM_isHermitian`, `H0_isHermitian`: Hermiticity.
* `locM_zc_zc`, `locM_mulVec_zc`, `locM_mulVec_unpaired`, `H0_mulVec_coefOf`, `H0_apply_coefOf`,
  `H0_maps_paired`: `H0` maps the paired span to itself, with coefficients given by `H0coef`.
* `hc_eq`, `H0_apply_real`, `qf_H0_prodState`: on real coefficient vectors `H0` agrees with `H2Traj.Hzero`,
  and `qf (H0 h) (prodState φ) = H2Traj.Eprod EB EA J φ`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C

/-- local paired state `B²` (`false`) / `A²` (`true`) -/
def ob (u : Bool) : Orb → Bool := if u then A2 else B2

/-- `false ↦ 0`, `true ↦ 1` (index in the `{B², A²}` basis of `H2Traj`) -/
def idx (u : Bool) : Fin 2 := if u then 1 else 0

/-- bit-vector of a paired configuration as a `H2Traj.Cfg` -/
def toF {m : ℕ} (b : Fin m → Bool) : H2Traj.Cfg (Fin m) := fun r => if b r then 1 else 0

lemma B2_ne_A2 : B2 ≠ A2 := by
  intro h; have := congrFun h (0, 0); simp [B2, A2] at this

lemma ob_injective : Function.Injective ob := by
  intro u v h
  cases u <;> cases v <;> simp_all [ob, B2_ne_A2, B2_ne_A2.symm]

lemma locOcc_zc {m : ℕ} (b : Fin m → Bool) (r : Fin m) : locOcc (zc b).1 r = ob (b r) := by
  funext o; cases hb : b r <;> simp [locOcc, zc, pairedOcc, hb, ob, B2, A2]

lemma eq_of_locOcc {m : ℕ} (x y : Cfg m) (h : ∀ r, locOcc x.1 r = locOcc y.1 r) : x = y :=
  Subtype.ext (funext fun ⟨r, o⟩ => congrFun (h r) o)

lemma toEuclideanLin_apply'' {Z : Type*} [Fintype Z] [DecidableEq Z] (M : Matrix Z Z ℂ)
    (v : EuclideanSpace ℂ Z) (z : Z) :
    (Matrix.toEuclideanLin M v) z = (M *ᵥ v.ofLp) z := by
  simp [Matrix.toLpLin_apply]

/-! ### Hermiticity -/

theorem locM_isHermitian {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} (hh : h.IsHermitian)
    (r : Fin m) : (locM r h).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, locM]
  by_cases hc : ∀ r', r' ≠ r → locOcc y.1 r' = locOcc x.1 r'
  · have hc' : ∀ r', r' ≠ r → locOcc x.1 r' = locOcc y.1 r' := fun r' hr => (hc r' hr).symm
    rw [ite_eq_left hc, ite_eq_left hc']
    exact hh.apply _ _
  · have hc' : ¬ ∀ r', r' ≠ r → locOcc x.1 r' = locOcc y.1 r' :=
      fun H => hc fun r' hr => (H r' hr).symm
    simp [hc, hc']

theorem H0_isHermitian {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} (hh : h.IsHermitian) :
    (H0 (m := m) h).IsHermitian := by
  unfold H0
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ => locM_isHermitian hh r

/-! ### Action on the paired span -/

lemma locM_zc_zc {m : ℕ} (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (r : Fin m) (b b' : Fin m → Bool) :
    locM r h (zc b) (zc b') =
      if (∀ r', r' ≠ r → b r' = b' r') then h (ob (b r)) (ob (b' r)) else 0 := by
  unfold locM
  simp only [locOcc_zc, ob_injective.eq_iff]

lemma locM_mulVec_zc {m : ℕ} (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (r : Fin m)
    (c : (Fin m → Bool) → ℂ) (b : Fin m → Bool) :
    (locM r h *ᵥ (coefOf c).ofLp) (zc b) = ∑ a : Bool, h (ob (b r)) (ob a) * c (Function.update b r a) := by
  rw [Matrix.mulVec, dotProduct]
  rw [sum_cfg_of_supp (fun x => locM r h (zc b) x * (coefOf c).ofLp x)
    (fun z hz => by simp [coefOf_apply_of_not_range c z hz])]
  simp only [locM_zc_zc]
  have e : ∀ b' : Fin m → Bool, (coefOf c).ofLp (zc b') = c b' := fun b' => coefOf_apply_zc c b'
  simp only [e]
  have hsub : ∑ b' : Fin m → Bool, (if (∀ r', r' ≠ r → b r' = b' r') then h (ob (b r)) (ob (b' r)) else 0) * c b'
      = ∑ b' ∈ (univ : Finset Bool).image (fun a => Function.update b r a),
          (if (∀ r', r' ≠ r → b r' = b' r') then h (ob (b r)) (ob (b' r)) else 0) * c b' := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b' _ hb'
    have : ¬ ∀ r', r' ≠ r → b r' = b' r' := by
      intro H
      apply hb'
      refine Finset.mem_image.2 ⟨b' r, Finset.mem_univ _, ?_⟩
      funext r'
      by_cases hr : r' = r
      · subst hr; simp
      · simp [Function.update_of_ne hr, H r' hr]
    simp [this]
  rw [hsub, Finset.sum_image (fun a _ a' _ hh => by simpa using congrFun hh r)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ite_eq_left (fun r' hr => by simp [Function.update_of_ne hr])]
  simp

lemma locM_mulVec_unpaired {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ}
    (hcl : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0) (r : Fin m)
    (c : (Fin m → Bool) → ℂ) (y : Cfg m) (hy : ¬ IsPaired y) :
    (locM r h *ᵥ (coefOf c).ofLp) y = 0 := by
  rw [Matrix.mulVec, dotProduct]
  rw [sum_cfg_of_supp (fun x => locM r h y x * (coefOf c).ofLp x)
    (fun z hz => by simp [coefOf_apply_of_not_range c z hz])]
  apply Finset.sum_eq_zero
  intro b' _
  unfold locM
  split_ifs with hc
  · by_cases hyr : locOcc y.1 r = B2 ∨ locOcc y.1 r = A2
    · exfalso
      apply hy
      have : ∃ a, locOcc y.1 r = ob a := by
        rcases hyr with h1 | h1
        · exact ⟨false, by simp [ob, h1]⟩
        · exact ⟨true, by simp [ob, h1]⟩
      obtain ⟨a, ha⟩ := this
      refine ⟨Function.update b' r a, eq_of_locOcc _ _ fun r' => ?_⟩
      rw [locOcc_zc]
      by_cases hr : r' = r
      · subst hr; simp [ha]
      · rw [hc r' hr, locOcc_zc]; simp [Function.update_of_ne hr]
    · push Not at hyr
      have h1 := hcl _ hyr.1 hyr.2
      have : (zc b').1 = (zc b').1 := rfl
      rw [locOcc_zc]
      cases hb : b' r <;> simp [ob, h1.1, h1.2]
  · simp
  

/-- coefficient map of `H0` on the paired span: `(H0 c)(b) = Σ_r Σ_a h(b_r, a) c(b[r ↦ a])` -/
def H0coef {m : ℕ} (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (c : (Fin m → Bool) → ℂ) :
    (Fin m → Bool) → ℂ :=
  fun b => ∑ r, ∑ a : Bool, h (ob (b r)) (ob a) * c (Function.update b r a)

theorem H0_mulVec_coefOf {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ}
    (hcl : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0) (c : (Fin m → Bool) → ℂ) :
    H0 (m := m) h *ᵥ (coefOf c).ofLp = (coefOf (H0coef h c)).ofLp := by
  funext y
  unfold H0
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  by_cases hy : IsPaired y
  · obtain ⟨b, rfl⟩ := hy
    rw [coefOf_apply_zc]
    simp only [locM_mulVec_zc]
    rfl
  · rw [Finset.sum_eq_zero (fun r _ => locM_mulVec_unpaired hcl r c y hy)]
    have := coefOf_apply_of_not_paired (H0coef h c) y hy
    exact this.symm

theorem H0_apply_coefOf {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ}
    (hcl : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0) (c : (Fin m → Bool) → ℂ) :
    Matrix.toEuclideanLin (H0 (m := m) h) (coefOf c) = coefOf (H0coef h c) := by
  ext z
  rw [toEuclideanLin_apply'', H0_mulVec_coefOf hcl]

/-- `H0` maps the paired span into itself -/
theorem H0_maps_paired {m : ℕ} {h : Matrix (Orb → Bool) (Orb → Bool) ℂ}
    (hcl : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0) (c : (Fin m → Bool) → ℂ) :
    ∃ c', Matrix.toEuclideanLin (H0 (m := m) h) (coefOf c) = coefOf c' :=
  ⟨_, H0_apply_coefOf hcl c⟩

/-! ### Matching `Trajectory.Hzero` -/

lemma idx_injective : Function.Injective idx := by
  intro u v h; cases u <;> cases v <;> simp_all [idx]

lemma toF_update {m : ℕ} (b : Fin m → Bool) (r : Fin m) (a : Bool) :
    toF (Function.update b r a) = Function.update (toF b) r (idx a) := by
  funext r'
  by_cases hr : r' = r
  · subst hr; simp [toF, idx]
  · simp [toF, Function.update_of_ne hr]

lemma toF_bijective {m : ℕ} : Function.Bijective (toF (m := m)) := by
  constructor
  · intro b b' hb
    funext r
    have := congrFun hb r
    simp only [toF] at this
    cases h1 : b r <;> cases h2 : b' r <;> simp_all
  · intro x
    refine ⟨fun r => decide (x r = 1), ?_⟩
    funext r
    simp only [toF]
    rcases (by omega : x r = 0 ∨ x r = 1) with h0 | h0 <;> simp [h0]

/-- the `{B², A²}` block of `h` is `hpair EB EA J` -/
theorem hc_eq {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) (u a : Bool) :
    h (ob u) (ob a) = ((H2Pair.hpair EB EA J (idx u) (idx a) : ℝ) : ℂ) := by
  have hJ' : h B2 A2 = (J : ℂ) := by
    rw [← chem.herm.apply B2 A2, chem.blockJ]; simp
  cases u <;> cases a <;> simp [ob, idx, H2Pair.hpair, chem.blockB, chem.blockA, chem.blockJ, hJ']

/-- **`H0` on the paired span is `Trajectory.Hzero`**, under the coefficient map `toF`. -/
theorem H0_apply_real {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) {m : ℕ} (v : H2Traj.Cfg (Fin m) → ℝ) :
    Matrix.toEuclideanLin (H0 (m := m) h) (coefOf (fun b => ((v (toF b) : ℝ) : ℂ))) =
      coefOf (fun b => ((H2Traj.Hzero (H2Pair.hpair EB EA J) v (toF b) : ℝ) : ℂ)) := by
  rw [H0_apply_coefOf (fun y h1 h2 => chem.closed y h1 h2)]
  congr 1
  funext b
  simp only [H0coef, hc_eq chem, H2Traj.Hzero, H2Traj.locOp]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, Fin.sum_univ_two]
  simp only [toF_update]
  have e1 : (toF b) r = idx (b r) := by simp [toF, idx]
  rw [e1]
  have e2 : ∀ a : Bool, ((idx a : Fin 2) = 0 ∧ a = false) ∨ ((idx a : Fin 2) = 1 ∧ a = true) := by
    intro a; cases a <;> simp [idx]
  simp [idx]
  ring

/-- **Energy of product states**: `⟨ψ_φ, H0 ψ_φ⟩ = Σ_r e(φ_r)` (cf. `Trajectory.energy_prod`). -/
theorem qf_H0_prodState {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w) {m : ℕ} (φ : Fin m → ℝ) :
    qf (H0 (m := m) h) (prodState φ) = ∑ r, H2Pair.energy EB EA J (φ r) := by
  have hps : prodState φ = coefOf (fun b => ((H2Traj.prodv (H2Traj.etaF φ) (toF b) : ℝ) : ℂ)) := rfl
  unfold qf
  rw [hps, H0_apply_real chem, inner_coefOf]
  have h1 : (∑ b : Fin m → Bool, (starRingEnd ℂ) ((H2Traj.prodv (H2Traj.etaF φ) (toF b) : ℝ) : ℂ) *
      ((H2Traj.Hzero (H2Pair.hpair EB EA J) (H2Traj.prodv (H2Traj.etaF φ)) (toF b) : ℝ) : ℂ))
      = ((H2Traj.ipv (H2Traj.prodv (H2Traj.etaF φ))
          (H2Traj.Hzero (H2Pair.hpair EB EA J) (H2Traj.prodv (H2Traj.etaF φ))) : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    congr 1
    exact Fintype.sum_bijective toF toF_bijective _ _ (fun _ => rfl)
  rw [h1, H2Traj.energy_prod]
  simp

end H2C
end ASQCI
