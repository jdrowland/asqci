import ASQCI.H2C.Model

/-!
# H₂ chain: paired configurations and coefficient vectors

Basic facts on the paired sector of `Cfg m` (each molecule doubly occupied in `B²` or `A²`).
* `zc_injective`, `nontrivial_cfg`, `IsPaired`, `isPaired_iff_range`, `isPaired_iff`: the embedding
  `zc : (Fin m → Bool) → Cfg m` and its range.
* `coefOf c`: the vector with coefficients `c b` on `zc b` and `0` elsewhere; `coefOf_apply_zc`,
  `norm_sq_coefOf`, `inner_coefOf`, `coefOf_add`, `coefOf_smul`, `coefLin`, `coefOf_injective`.
* Product states: `prodState_eq_coefOf`, `prodState_apply_zc`, `norm_prodState`, `norm_psiInit`
  (`‖prodState φ‖ = 1`), and the support facts `S0_paired`, `psiInit_apply_of_not_paired`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C

/-- `zc` is injective -/
theorem zc_injective {m : ℕ} : Function.Injective (zc (m := m)) := by
  intro b b' h
  funext r
  have h1 : pairedOcc b = pairedOcc b' := congrArg Subtype.val h
  have h2 := congrFun h1 (r, (0, 0))
  have h3 := congrFun h1 (r, (1, 0))
  simp only [pairedOcc, decide_eq_decide] at h2 h3
  cases hb : b r <;> cases hb' : b' r <;> simp_all

theorem nontrivial_cfg {m : ℕ} (hm : 1 ≤ m) : Nontrivial (Cfg m) := by
  refine ⟨⟨zc (fun _ => false), zc (fun _ => true), fun h => ?_⟩⟩
  have := congrFun (zc_injective h) ⟨0, hm⟩
  simp at this

/-- paired configurations -/
def IsPaired {m : ℕ} (x : Cfg m) : Prop := ∃ b, x = zc b

noncomputable instance {m : ℕ} (x : Cfg m) : Decidable (IsPaired x) := by unfold IsPaired; infer_instance

theorem isPaired_iff_range {m : ℕ} (x : Cfg m) : IsPaired x ↔ x ∈ Set.range (zc (m := m)) := by
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩

/-- explicit characterization: every molecule has both spins equal in each orbital and exactly one
orbital occupied -/
theorem isPaired_iff {m : ℕ} (x : Cfg m) : IsPaired x ↔
    ∀ r : Fin m, x.1 (r, (0, 0)) = x.1 (r, (0, 1)) ∧ x.1 (r, (1, 0)) = x.1 (r, (1, 1)) ∧
      x.1 (r, (0, 0)) ≠ x.1 (r, (1, 0)) := by
  constructor
  · rintro ⟨b, rfl⟩ r
    cases hb : b r <;> simp [zc, pairedOcc, hb]
  · intro h
    refine ⟨fun r => x.1 (r, (1, 0)), Subtype.ext ?_⟩
    funext ⟨r, o, s⟩
    obtain ⟨h1, h2, h3⟩ := h r
    simp only [zc, pairedOcc]
    fin_cases o <;> fin_cases s <;> simp_all
    all_goals
      cases h4 : x.1 (r, 0, 1) <;> cases h5 : x.1 (r, 1, 1) <;> simp_all

/-! ### Coefficient view -/

/-- vector on `Cfg m` with coefficient `c b` on `zc b` and `0` elsewhere -/
noncomputable def coefOf {m : ℕ} (c : (Fin m → Bool) → ℂ) : EuclideanSpace ℂ (Cfg m) :=
  ∑ b : Fin m → Bool, c b • EuclideanSpace.single (zc b) 1

theorem coefOf_apply_zc {m : ℕ} (c : (Fin m → Bool) → ℂ) (b : Fin m → Bool) :
    coefOf c (zc b) = c b := by
  unfold coefOf
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    have : zc b ≠ zc b' := fun h => hb' (zc_injective h).symm
    simp [this]
  · simp

theorem coefOf_apply_of_not_range {m : ℕ} (c : (Fin m → Bool) → ℂ) (z : Cfg m)
    (hz : z ∉ Set.range (zc (m := m))) : coefOf c z = 0 := by
  unfold coefOf
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  have : z ≠ zc b := fun h => hz ⟨b, h.symm⟩
  simp [this]

theorem coefOf_apply_of_not_paired {m : ℕ} (c : (Fin m → Bool) → ℂ) (z : Cfg m)
    (hz : ¬ IsPaired z) : coefOf c z = 0 :=
  coefOf_apply_of_not_range c z (fun h => hz ((isPaired_iff_range z).2 h))

/-- sums over `Cfg m` of functions supported on paired configurations reduce to sums over `b` -/
theorem sum_cfg_of_supp {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Cfg m → α)
    (hf : ∀ z, z ∉ Set.range (zc (m := m)) → f z = 0) :
    ∑ z, f z = ∑ b : Fin m → Bool, f (zc b) := by
  rw [← Finset.sum_image (f := f) (fun a _ b _ h => zc_injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  apply hf
  rintro ⟨b, rfl⟩
  exact hz (Finset.mem_image_of_mem _ (Finset.mem_univ b))

theorem norm_sq_coefOf {m : ℕ} (c : (Fin m → Bool) → ℂ) :
    ‖coefOf c‖ ^ 2 = ∑ b, ‖c b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [sum_cfg_of_supp (fun z => ‖(coefOf c) z‖ ^ 2)]
  · simp [coefOf_apply_zc]
  · intro z hz; simp [coefOf_apply_of_not_range c z hz]

theorem inner_coefOf {m : ℕ} (c d : (Fin m → Bool) → ℂ) :
    ⟪coefOf c, coefOf d⟫_ℂ = ∑ b, (starRingEnd ℂ) (c b) * d b := by
  rw [PiLp.inner_apply]
  rw [sum_cfg_of_supp (fun z => ⟪(coefOf c) z, (coefOf d) z⟫_ℂ)]
  · simp [coefOf_apply_zc, mul_comm]
  · intro z hz; simp [coefOf_apply_of_not_range c z hz]

theorem coefOf_add {m : ℕ} (c d : (Fin m → Bool) → ℂ) : coefOf (c + d) = coefOf c + coefOf d := by
  unfold coefOf; simp [add_smul, Finset.sum_add_distrib]

theorem coefOf_smul {m : ℕ} (a : ℂ) (c : (Fin m → Bool) → ℂ) : coefOf (a • c) = a • coefOf c := by
  unfold coefOf; simp [Finset.smul_sum, smul_smul]

/-- `coefOf` as a linear map -/
noncomputable def coefLin (m : ℕ) : ((Fin m → Bool) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Cfg m) where
  toFun := coefOf
  map_add' := coefOf_add
  map_smul' := coefOf_smul

theorem coefOf_injective {m : ℕ} : Function.Injective (coefOf (m := m)) := by
  intro c d h
  funext b
  rw [← coefOf_apply_zc c b, ← coefOf_apply_zc d b, h]

/-! ### Product states -/

/-- `prodState` is `coefOf` of the product coefficients -/
theorem prodState_eq_coefOf {m : ℕ} (φ : Fin m → ℝ) :
    prodState φ = coefOf (fun b => ((∏ r, H2Pair.eta (φ r) (if b r then 1 else 0) : ℝ) : ℂ)) := rfl

theorem prodState_apply_zc {m : ℕ} (φ : Fin m → ℝ) (b : Fin m → Bool) :
    prodState φ (zc b) = ((∏ r, H2Pair.eta (φ r) (if b r then 1 else 0) : ℝ) : ℂ) := by
  rw [prodState_eq_coefOf, coefOf_apply_zc]

theorem prodState_apply_of_not_range {m : ℕ} (φ : Fin m → ℝ) (z : Cfg m)
    (hz : z ∉ Set.range (zc (m := m))) : prodState φ z = 0 := by
  rw [prodState_eq_coefOf, coefOf_apply_of_not_range _ z hz]

theorem sum_prod_eta_sq {m : ℕ} (φ : Fin m → ℝ) :
    ∑ b : Fin m → Bool, (∏ r, H2Pair.eta (φ r) (if b r then 1 else 0)) ^ 2 = 1 := by
  have h : ∀ b : Fin m → Bool, (∏ r, H2Pair.eta (φ r) (if b r then 1 else 0)) ^ 2
      = ∏ r, (H2Pair.eta (φ r) (if b r then 1 else 0)) ^ 2 := fun b => (Finset.prod_pow _ _ _).symm
  simp_rw [h]
  rw [← Fintype.prod_sum (fun r (a : Bool) => (H2Pair.eta (φ r) (if a then 1 else 0)) ^ 2)]
  apply Finset.prod_eq_one
  intro r _
  simp [H2Pair.eta]

theorem norm_prodState {m : ℕ} (φ : Fin m → ℝ) : ‖prodState φ‖ = 1 := by
  have h : ‖prodState φ‖ ^ 2 = 1 := by
    rw [prodState_eq_coefOf, norm_sq_coefOf]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sum_prod_eta_sq φ
  have := norm_nonneg (prodState φ)
  nlinarith

theorem norm_psiInit (EB EA J : ℝ) (m : ℕ) : ‖psiInit EB EA J m‖ = 1 := norm_prodState _

theorem S0_subset_range (m : ℕ) : ∀ z ∈ S0 m, z ∈ Set.range (zc (m := m)) := by
  intro z hz
  simp only [S0, Finset.mem_singleton] at hz
  exact ⟨_, hz.symm⟩

theorem S0_paired (m : ℕ) : ∀ z ∈ S0 m, IsPaired z := fun z hz =>
  (isPaired_iff_range z).2 (S0_subset_range m z hz)

theorem psiInit_apply_of_not_paired (EB EA J : ℝ) (m : ℕ) (z : Cfg m) (hz : ¬ IsPaired z) :
    psiInit EB EA J m z = 0 :=
  prodState_apply_of_not_range _ z (fun h => hz ((isPaired_iff_range z).2 h))


end H2C
end ASQCI
