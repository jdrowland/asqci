import ASQCI.H2C.Reference
import ASQCI.H2C.PairExp
import ASQCI.H2.Perturbation
import ASQCI.H2.Trajectory

/-!
# Gradients of pool generators at product states

For `H = H⁰ + c + V` with `‖V‖ ≤ ε` (`H⁰ = H0 h`, a sum of local terms), bounds the ADAPT gradient
`grad P B (prodState φ) = ⟨ψ, [H, B] ψ⟩` of a pool generator `B` at a product state of pair angles.
* `comm_bound`: `|⟨ψ,[V,B]ψ⟩| ≤ 2ε` for `‖B‖ ≤ 1`; `comm_split`, `Hop_decomp`, `H0_comm_zero`: splitting of
  the commutator into the `H⁰` part and the `V` part.
* `grad_case_i`: generators with no paired-to-paired matrix elements have `|grad| ≤ 2ε`.
* `grad_case_ii`: a local pair generator of molecule `r` with sign `σ = ±1` has
  `|grad + σ · H2Traj.gradLoc EB EA J r φ| ≤ 2ε` (`Eprod_deriv`, `H0_part_ii`).
* `grad_case_ii_zero`: the gradient vanishes exactly at a site minimizer of the true energy.
These feed `TrajDerive.select_step`; the zero-coupling analogue is `H2Traj` (`gradLoc_eq`).
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace GradProd

variable {m : ℕ}

/-- inner product of a paired vector with `B (paired vector)` vanishes in case (i) -/
lemma inner_coefOf_B {B : Op (Cfg m)}
    (hz : ∀ b b' : Fin m → Bool,
      inner ℂ (EuclideanSpace.single (zc b') (1 : ℂ)) (B (EuclideanSpace.single (zc b) (1 : ℂ))) = 0)
    (c d : (Fin m → Bool) → ℂ) : inner ℂ (coefOf c) (B (coefOf d)) = 0 := by
  unfold coefOf
  rw [map_sum, sum_inner]
  apply Finset.sum_eq_zero; intro b' _
  simp only [map_smul, inner_sum, inner_smul_right, inner_smul_left]
  apply Finset.sum_eq_zero; intro b _
  rw [hz b b']; simp

/-- `|⟨ψ,[V,B]ψ⟩| ≤ 2ε` for operators -/
lemma comm_bound {V B : Op (Cfg m)} {ε : ℝ}
    (hV : ∀ v, ‖V v‖ ≤ ε * ‖v‖) (hB : ‖B‖ ≤ 1) {ψ : EuclideanSpace ℂ (Cfg m)} (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ ψ (comm V B ψ)‖ ≤ 2 * ε := by
  have hA : ∀ v, ‖B v‖ ≤ ‖v‖ := fun v => by
    have := B.le_opNorm v
    nlinarith [norm_nonneg v, norm_nonneg B]
  have h0 : 0 ≤ ε := by
    have := hV ψ; rw [hψ] at this; linarith [norm_nonneg (V ψ)]
  simp only [Adapt.comm, sub_apply, mul_apply_eq_comp, inner_sub_right]
  have b1 : ‖inner ℂ ψ (V (B ψ))‖ ≤ ε := by
    calc _ ≤ ‖ψ‖ * ‖V (B ψ)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (ε * ‖B ψ‖) := by rw [hψ]; exact mul_le_mul_of_nonneg_left (hV _) (by norm_num)
      _ ≤ 1 * (ε * 1) := by
          have := hA ψ; rw [hψ] at this
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this h0) (by norm_num)
      _ = ε := by ring
  have b2 : ‖inner ℂ ψ (B (V ψ))‖ ≤ ε := by
    calc _ ≤ ‖ψ‖ * ‖B (V ψ)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖V ψ‖ := by rw [hψ]; exact mul_le_mul_of_nonneg_left (hA _) (by norm_num)
      _ ≤ 1 * (ε * 1) := by
          have := hV ψ; rw [hψ] at this
          exact mul_le_mul_of_nonneg_left this (by norm_num)
      _ = ε := by ring
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * ε := by linarith

section
variable {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
  {P : Setting (Cfg m)} [Nontrivial (Cfg m)] {c ε : ℝ}

omit [Nontrivial (Cfg m)] in
/-- decomposition `H = H0 + c + V` as operators -/
lemma Hop_decomp (P : Setting (Cfg m)) (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (c : ℝ) :
    Hop P = Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)
      + (c : ℂ) • (1 : Op (Cfg m))
      + Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) := by
  unfold Hop
  have e : P.H = H0 h + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) + (P.H - H0 h - (c : ℂ) • 1) := by abel
  conv_lhs => rw [e]
  simp only [map_add, map_smul, map_one]


omit [Nontrivial (Cfg m)] in
lemma H0op_apply (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (v : EuclideanSpace ℂ (Cfg m)) :
    Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h) v = Matrix.toEuclideanLin (H0 h) v := by
  have := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) (H0 (m := m) h)
  exact congrArg (fun f => f v) this

omit [Nontrivial (Cfg m)] in
lemma comm_split (P : Setting (Cfg m)) (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (c : ℝ) (B : Op (Cfg m))
    (ψ : EuclideanSpace ℂ (Cfg m)) :
    grad P B ψ =
      (inner ℂ ψ (Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B ψ)).re
      + (inner ℂ ψ (Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
          (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) B ψ)).re := by
  unfold grad gradC
  rw [Hop_decomp P h c]
  have : Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h) + (c : ℂ) • (1 : Op (Cfg m))
      + Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) B
      = Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B
        + Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
          (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) B := by
    unfold Adapt.comm
    ext v
    simp [sub_apply, mul_apply_eq_comp]
    abel
  rw [this]
  simp [inner_add_right]

omit [Nontrivial (Cfg m)] in
lemma H0_comm_zero {h : Matrix (Orb → Bool) (Orb → Bool) ℂ}
    (hh : h.IsHermitian) (hcl : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0)
    {B : Op (Cfg m)}
    (hz : ∀ b b' : Fin m → Bool,
      inner ℂ (EuclideanSpace.single (zc b') (1 : ℂ)) (B (EuclideanSpace.single (zc b) (1 : ℂ))) = 0)
    (d : (Fin m → Bool) → ℂ) :
    inner ℂ (coefOf d) (Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B (coefOf d)) = 0 := by
  have hsym : (Matrix.toEuclideanLin (H0 (m := m) h)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (H0_isHermitian hh)
  have hd' := H0_apply_coefOf (m := m) hcl d
  simp only [Adapt.comm, sub_apply, mul_apply_eq_comp, inner_sub_right]
  rw [H0op_apply, H0op_apply, hd', ← hsym (coefOf d), hd']
  rw [inner_coefOf_B hz, inner_coefOf_B hz]; simp

variable (chem : H2Chem h EB EA J Dl w)
include chem

omit [Nontrivial (Cfg m)] in
/-- **Gradient of a case-(i) generator** at a product state is `≤ 2ε` (the `H0` part is exactly `0`). -/
theorem grad_case_i
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    {B : Op (Cfg m)} (hBn : ‖B‖ ≤ 1)
    (hz : ∀ b b' : Fin m → Bool,
      inner ℂ (EuclideanSpace.single (zc b') (1 : ℂ)) (B (EuclideanSpace.single (zc b) (1 : ℂ))) = 0)
    (φ : Fin m → ℝ) : |grad P B (prodState φ)| ≤ 2 * ε := by
  rw [comm_split P h c B]
  have h0 : (inner ℂ (prodState φ) (Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B
      (prodState φ))).re = 0 := by
    rw [prodState_eq_coefOf, H0_comm_zero chem.herm chem.closed hz]; simp
  rw [h0, zero_add]
  have hn : ‖prodState φ‖ = 1 := norm_prodState φ
  have hVop : ∀ v, ‖(Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) v‖ ≤ ε * ‖v‖ := fun v => by
    have := hV v
    have e := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))
    rw [show (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) v = _ from congrArg (fun f => f v) e]
    exact this
  exact (Complex.abs_re_le_norm _).trans (comm_bound hVop hBn hn)


omit chem in
omit [Nontrivial (Cfg m)] in
lemma Eprod_deriv (hJ : 0 < J) (hd : 0 < H2Pair.dl EB EA) (φ : Fin m → ℝ) (r : Fin m) (s : ℝ) :
    HasDerivAt (fun t : ℝ => H2Traj.Eprod EB EA J (Function.update φ r (φ r - s * t)))
      (-s * (2 * H2Pair.Om EB EA J * Real.sin (2 * (φ r - H2Pair.thg EB EA J)))) 0 := by
  have hE : ∀ x : ℝ, H2Traj.Eprod EB EA J (Function.update φ r x)
      = (∑ i ∈ univ.erase r, H2Pair.energy EB EA J (φ i)) + H2Pair.energy EB EA J x := by
    intro x
    unfold H2Traj.Eprod
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ r), add_comm]
    have h3 : ∑ i ∈ univ.erase r, H2Pair.energy EB EA J (Function.update φ r x i)
        = ∑ i ∈ univ.erase r, H2Pair.energy EB EA J (φ i) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h3, Function.update_self]
  simp_rw [hE]
  have hin : HasDerivAt (fun t : ℝ => φ r - s * t) (-s) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul s).const_sub (φ r)
  have h1 := H2Pair.energy_deriv (EB := EB) (EA := EA) hJ hd (φ r - s * 0)
  have h2 := (h1.comp (0:ℝ) hin).const_add (∑ i ∈ univ.erase r, H2Pair.energy EB EA J (φ i))
  convert h2 using 1
  simp; ring

omit [Nontrivial (Cfg m)] in
/-- common setup: the `H0` part of the gradient of a case-(ii) generator -/
lemma H0_part_ii
    {B : Op (Cfg m)} (hBa : star B = -B) {r : Fin m} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (φ : Fin m → ℝ) :
    (inner ℂ (prodState φ) (Adapt.comm (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B
      (prodState φ))).re = -σ.re * H2Traj.gradLoc EB EA J r φ := by
  have hd1 := hasDerivAt_re (hasDerivAt_form (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) B hBa
    (prodState φ) 0)
  simp only [ev_zero, one_apply_eq_self] at hd1
  have hfun : (fun t : ℝ => (inner ℂ (ev B t (prodState φ))
      ((Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (H0 h)) (ev B t (prodState φ)))).re)
      = fun t : ℝ => H2Traj.Eprod EB EA J (Function.update φ r (φ r - σ.re * t)) := by
    funext t
    rw [PairExp.ev_prodState hσ hact φ t, H0op_apply]
    exact qf_H0_prodState chem (Function.update φ r (φ r - σ.re * t))
  rw [hfun] at hd1
  rw [H2Traj.gradLoc_eq chem.J_pos chem.dl_pos]
  have := hd1.unique (Eprod_deriv (EB := EB) (EA := EA) chem.J_pos chem.dl_pos φ r σ.re)
  rw [this]

omit [Nontrivial (Cfg m)] in
/-- **Gradient of a case-(ii) generator** (molecule `r`, sign `σ`) at a product state:
`|g_B + σ · gradLoc_r| ≤ 2ε`, where `gradLoc_r = dE_r/dφ_r = 2Ω sin 2(φ_r - θ_g)` is the zero-coupling local gradient
(`e^{tB}` shifts `φ_r ↦ φ_r - σ t`). -/
theorem grad_case_ii
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    {B : Op (Cfg m)} (hBa : star B = -B) (hBn : ‖B‖ ≤ 1) {r : Fin m} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (φ : Fin m → ℝ) :
    |grad P B (prodState φ) + σ.re * H2Traj.gradLoc EB EA J r φ| ≤ 2 * ε := by
  rw [comm_split P h c B, H0_part_ii chem hBa hσ hact φ]
  have hn : ‖prodState φ‖ = 1 := norm_prodState φ
  have hVop : ∀ v, ‖(Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) v‖ ≤ ε * ‖v‖ := fun v => by
    have := hV v
    have e := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))
    rw [show (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)
      (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) v = _ from congrArg (fun f => f v) e]
    exact this
  have := (Complex.abs_re_le_norm _).trans (comm_bound hVop hBn hn)
  have e : -σ.re * H2Traj.gradLoc EB EA J r φ + (inner ℂ (prodState φ) (Adapt.comm
      (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) B
      (prodState φ))).re + σ.re * H2Traj.gradLoc EB EA J r φ
      = (inner ℂ (prodState φ) (Adapt.comm
      (Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ))) B
      (prodState φ))).re := by ring
  rw [e]; exact this

omit chem in
/-- **Exact vanishing at a site minimizer**: if `φ_r` minimizes the TRUE energy `⟨ψ, P.H ψ⟩` over the
molecule-`r` angle (all `t`), the case-(ii) gradient of molecule `r` is exactly `0`. -/
theorem grad_case_ii_zero
    {B : Op (Cfg m)} (hBa : star B = -B) {r : Fin m} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (φ : Fin m → ℝ)
    (hmin : ∀ t : ℝ, qf P.H (prodState φ) ≤ qf P.H (prodState (Function.update φ r t))) :
    grad P B (prodState φ) = 0 := by
  have hd := hasDerivAt_energy P hBa (prodState φ)
  have hfun : (fun t : ℝ => qf P.H (ev B t (prodState φ)))
      = fun t : ℝ => qf P.H (prodState (Function.update φ r (φ r - σ.re * t))) := by
    funext t; rw [PairExp.ev_prodState hσ hact φ t]
  rw [hfun] at hd
  refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hd
  have := hmin (φ r - σ.re * t)
  simpa using this

end
end GradProd
end H2C
end ASQCI
