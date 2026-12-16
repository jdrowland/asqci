import ASQCI.H2C.Mol.Blocks
import ASQCI.H2C.Mol.Overlap
import ASQCI.H2C.Mol.Kinetic
import ASQCI.H2C.Mol.Lowdin
import ASQCI.H2C.Mol.Coulomb

open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real Filter Asymptotics

/-!
# Coefficient asymptotics of the H₂ chain

`|hChain - hBlk| ≤ K/d` and `|gChain - gBlk| ≤ K/d` for all index tuples, `d ≥ d0` (`Coeff.coeff_asymptotics`).
Proof outline: Löwdin orbitals and fragment MOs are finite combinations `orb` of normalized atomic Gaussians
(`oneE_orb`, `twoE_orb` expand the integrals); `lowdin = frag + dv` with `dv` Gaussian small (`invSqrt_ovl_close`);
main parts: same-molecule terms equal the isolated-molecule integrals by translation up to the nuclear
attraction to the other molecules' nuclei (`O(1/d)`, `main_h_same`), inter-molecule terms are exponentially small
(kinetic, nuclear, `(ab|cd)` with `a,b` or `c,d` on different molecules) or the direct Coulomb `(aa|bb)` `O(1/d)` (`G_far`).
Uses the `Sm f := f =O[atTop] (1/d)` calculus.
-/

namespace ASQCI.H2C.Mol
namespace Coeff

theorem sum_mul4 {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    (∑ α, a α) * (∑ β, b β) * (∑ γ, c γ) * (∑ δ, d δ) =
      ∑ α, ∑ β, ∑ γ, ∑ δ, a α * b β * c γ * d δ := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- finite linear combination of atomic orbitals -/
noncomputable def orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (c : ι → ℝ) : R3 → ℝ :=
  fun x => ∑ α, c α * chi B (P α) x

theorem hasGradientAt_orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (c : ι → ℝ) (x : R3) :
    HasGradientAt (orb B P c) (∑ α, c α • gradient (chi B (P α)) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : ∀ α ∈ (univ : Finset ι), HasFDerivAt (fun y => c α * chi B (P α) y)
      (c α • (InnerProductSpace.toDual ℝ R3) (gradient (chi B (P α)) x)) x := fun α _ => by
    have := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_chi B (P α) x))
    rw [← gradient_chi] at this
    exact this.const_mul (c α)
  have := HasFDerivAt.fun_sum h
  have e : (InnerProductSpace.toDual ℝ R3) (∑ α, c α • gradient (chi B (P α)) x) =
      ∑ i, c i • (InnerProductSpace.toDual ℝ R3) (gradient (chi B (P i)) x) := by
    simp [map_sum, map_smul]
  rw [e]; exact this

theorem gradient_orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (c : ι → ℝ) (x : R3) :
    gradient (orb B P c) x = ∑ α, c α • gradient (chi B (P α)) x :=
  (hasGradientAt_orb B P c x).gradient


theorem oneE_orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (nuc : Finset R3) (c c' : ι → ℝ) :
    oneE nuc (orb B P c) (orb B P c') =
      ∑ α, ∑ β, c α * c' β * oneE nuc (chi B (P α)) (chi B (P β)) := by
  have hk : ∀ x : R3, ⟪gradient (orb B P c) x, gradient (orb B P c') x⟫ =
      ∑ α, ∑ β, c α * c' β * ⟪gradient (chi B (P α)) x, gradient (chi B (P β)) x⟫ := by
    intro x
    rw [gradient_orb, gradient_orb, sum_inner]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hc : ∀ (N : R3) (x : R3), orb B P c x * orb B P c' x / ‖x - N‖ =
      ∑ α, ∑ β, c α * c' β * (chi B (P α) x * chi B (P β) x / ‖x - N‖) := by
    intro N x
    unfold orb
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  have h1 : ∫ x, ⟪gradient (orb B P c) x, gradient (orb B P c') x⟫ =
      ∑ α, ∑ β, c α * c' β * ∫ x, ⟪gradient (chi B (P α)) x, gradient (chi B (P β)) x⟫ := by
    simp_rw [hk]
    rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ (fun β _ =>
      (integrable_kin_chi B (P α) (P β)).const_mul _))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ (fun β _ => (integrable_kin_chi B (P α) (P β)).const_mul _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul]
  have h2 : ∀ N : R3, ∫ x, orb B P c x * orb B P c' x / ‖x - N‖ =
      ∑ α, ∑ β, c α * c' β * ∫ x, chi B (P α) x * chi B (P β) x / ‖x - N‖ := by
    intro N
    simp_rw [hc]
    rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ (fun β _ =>
      (integrable_chi_coulomb B (P α) (P β) N).const_mul _))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ (fun β _ => (integrable_chi_coulomb B (P α) (P β) N).const_mul _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul]
  unfold oneE
  simp_rw [h1, h2, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]


theorem twoE_eq_prod (f g h k : R3 → ℝ)
    (hi : Integrable (fun z : R3 × R3 => f z.1 * g z.1 * h z.2 * k z.2 / ‖z.1 - z.2‖)
      (volume : Measure (R3 × R3))) :
    twoE f g h k = ∫ z : R3 × R3, f z.1 * g z.1 * h z.2 * k z.2 / ‖z.1 - z.2‖ := by
  unfold twoE
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hi)]

theorem twoE_orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (c1 c2 c3 c4 : ι → ℝ) :
    twoE (orb B P c1) (orb B P c2) (orb B P c3) (orb B P c4) =
      ∑ α, ∑ β, ∑ γ, ∑ δ, c1 α * c2 β * c3 γ * c4 δ *
        twoE (chi B (P α)) (chi B (P β)) (chi B (P γ)) (chi B (P δ)) := by
  have hat : ∀ α β γ δ : ι, Integrable (fun z : R3 × R3 => chi B (P α) z.1 * chi B (P β) z.1 *
      chi B (P γ) z.2 * chi B (P δ) z.2 / ‖z.1 - z.2‖) (volume : Measure (R3 × R3)) :=
    fun α β γ δ => integrable_chi2 B (P α) (P β) (P γ) (P δ)
  have hpt : ∀ z : R3 × R3, orb B P c1 z.1 * orb B P c2 z.1 * orb B P c3 z.2 * orb B P c4 z.2 / ‖z.1 - z.2‖ =
      ∑ α, ∑ β, ∑ γ, ∑ δ, c1 α * c2 β * c3 γ * c4 δ *
        (chi B (P α) z.1 * chi B (P β) z.1 * chi B (P γ) z.2 * chi B (P δ) z.2 / ‖z.1 - z.2‖) := by
    intro z
    unfold orb
    rw [sum_mul4 (fun α => c1 α * chi B (P α) z.1) (fun β => c2 β * chi B (P β) z.1)
      (fun γ => c3 γ * chi B (P γ) z.2) (fun δ => c4 δ * chi B (P δ) z.2), Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hint : Integrable (fun z : R3 × R3 => orb B P c1 z.1 * orb B P c2 z.1 * orb B P c3 z.2 *
      orb B P c4 z.2 / ‖z.1 - z.2‖) (volume : Measure (R3 × R3)) := by
    simp_rw [hpt]
    exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun γ _ =>
      integrable_finsetSum _ fun δ _ => (hat α β γ δ).const_mul _
  rw [twoE_eq_prod _ _ _ _ hint]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun γ _ =>
      integrable_finsetSum _ fun δ _ => (hat α β γ δ).const_mul _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ (fun β _ => integrable_finsetSum _ fun γ _ =>
      integrable_finsetSum _ fun δ _ => (hat α β γ δ).const_mul _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_finsetSum _ (fun γ _ => integrable_finsetSum _ fun δ _ => (hat α β γ δ).const_mul _)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_finsetSum _ (fun δ _ => (hat α β γ δ).const_mul _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [integral_const_mul, twoE_eq_prod _ _ _ _ (hat α β γ δ)]


/-! ### atom positions and atomic matrix elements -/

noncomputable def PA (ds d : ℝ) (m : ℕ) : Fin m × Fin 2 → R3 := fun α => atom ds d α.1 α.2

noncomputable def Tat (B : SBasis) (ds d : ℝ) (m : ℕ) (α β : Fin m × Fin 2) : ℝ :=
  oneE (nuclei ds d m) (chi B (PA ds d m α)) (chi B (PA ds d m β))

noncomputable def Gat (B : SBasis) (ds d : ℝ) (m : ℕ) (α β γ δ : Fin m × Fin 2) : ℝ :=
  twoE (chi B (PA ds d m α)) (chi B (PA ds d m β)) (chi B (PA ds d m γ)) (chi B (PA ds d m δ))

theorem card_nuclei_le (ds d : ℝ) (m : ℕ) : ((nuclei ds d m).card : ℝ) ≤ 2 * m := by
  have : (nuclei ds d m).card ≤ m * 2 := by
    unfold nuclei
    calc _ ≤ (univ : Finset (Fin m × Fin 2)).card := Finset.card_image_le
      _ = m * 2 := by simp
  have h2 : ((nuclei ds d m).card : ℝ) ≤ ((m * 2 : ℕ) : ℝ) := by exact_mod_cast this
  simpa [mul_comm] using h2

theorem abs_oneE_le {nuc : Finset R3} (f g : R3 → ℝ) {K1 K2 : ℝ}
    (hk : |∫ x, ⟪gradient f x, gradient g x⟫| ≤ K1)
    (hc : ∀ N ∈ nuc, |∫ x, f x * g x / ‖x - N‖| ≤ K2) :
    |oneE nuc f g| ≤ K1 / 2 + nuc.card * K2 := by
  unfold oneE
  have h1 : |(1 / 2 : ℝ) * ∫ x, ⟪gradient f x, gradient g x⟫| ≤ K1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; linarith
  have h2 : |∑ N ∈ nuc, ∫ x, f x * g x / ‖x - N‖| ≤ nuc.card * K2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ N ∈ nuc, K2 := Finset.sum_le_sum hc
      _ = _ := by simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem T_unif (B : SBasis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ds d : ℝ) (m : ℕ) (α β : Fin m × Fin 2),
    |Tat B ds d m α β| ≤ K * (m + 1) := by
  obtain ⟨K1, κ1, hK1, hκ1, h1⟩ := exists_kin_bound B
  obtain ⟨K2, κ2, hK2, hκ2, h2⟩ := chi_coulomb_bound B
  refine ⟨K1 + 2 * K2, by positivity, fun ds d m α β => ?_⟩
  have := abs_oneE_le (nuc := nuclei ds d m) (chi B (PA ds d m α)) (chi B (PA ds d m β)) (K1 := K1) (K2 := K2)
    ((h1 _ _).trans (mul_le_of_le_one_right hK1.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖PA ds d m α - PA ds d m β‖]))))
    (fun N _ => (h2 _ _ _).trans (mul_le_of_le_one_right hK2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖PA ds d m α - PA ds d m β‖]))))
  unfold Tat
  refine this.trans ?_
  have hc := card_nuclei_le ds d m
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_right hc hK2]


/-! ### smallness calculus -/

/-- `f = O(1/d)` as `d → ∞` -/
def Sm (f : ℝ → ℝ) : Prop := f =O[atTop] (fun d : ℝ => d⁻¹)

theorem Sm.of_bound {f : ℝ → ℝ} (c d0 : ℝ) (h : ∀ d ≥ d0, |f d| ≤ c / d) : Sm f := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_ge_atTop (max d0 1)] with d hd
  have h1 : 0 < d := by linarith [le_max_right d0 1]
  have := h d (le_trans (le_max_left _ _) hd)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1)]
  calc |f d| ≤ c / d := this
    _ ≤ |c| / d := by gcongr; exact le_abs_self c
    _ = _ := by rw [div_eq_mul_inv]

theorem Sm.exists_bound {f : ℝ → ℝ} (h : Sm f) : ∃ c d0 : ℝ, 0 < d0 ∧ ∀ d ≥ d0, |f d| ≤ c / d := by
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound h
  obtain ⟨d0, hd0⟩ := eventually_atTop.1 (hc.and (eventually_ge_atTop 1))
  refine ⟨c, max d0 1, by positivity, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hd0 d (le_trans (le_max_left _ _) hd)
  have hd1 : 0 < d := by linarith [le_max_right d0 1, hd]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd1)] at h1
  calc |f d| ≤ c * d⁻¹ := h1
    _ = c / d := by rw [div_eq_mul_inv]

theorem gauss_le_inv {κ d : ℝ} (_hκ : 0 < κ) (hd : 0 < d) (h : 1 ≤ κ * d) : Real.exp (-κ * d ^ 2) ≤ 1 / d := by
  rw [neg_mul, Real.exp_neg]
  have h1 : d ≤ Real.exp (κ * d ^ 2) := by
    have := Real.add_one_le_exp (κ * d ^ 2)
    nlinarith
  rw [← one_div]
  exact one_div_le_one_div_of_le hd h1

theorem Sm.gauss {κ : ℝ} (hκ : 0 < κ) (c : ℝ) : Sm (fun d => c * Real.exp (-κ * d ^ 2)) := by
  refine Sm.of_bound |c| (max 1 (1 / κ)) fun d hd => ?_
  have h1 : 0 < d := by linarith [le_max_left 1 (1 / κ)]
  have h2 : 1 ≤ κ * d := by
    have := le_trans (le_max_right 1 (1 / κ)) hd
    rw [div_le_iff₀ hκ] at this; linarith
  have := gauss_le_inv hκ h1 h2
  calc |c * Real.exp (-κ * d ^ 2)| = |c| * Real.exp (-κ * d ^ 2) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |c| * (1 / d) := by gcongr
    _ = _ := by ring

theorem Sm.add {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun d => f d + g d) := IsBigO.add hf hg
theorem Sm.sub {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun d => f d - g d) := IsBigO.sub hf hg
theorem Sm.const_mul {f : ℝ → ℝ} (hf : Sm f) (c : ℝ) : Sm (fun d => c * f d) := IsBigO.const_mul_left hf c
theorem Sm.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, Sm (f i)) :
    Sm (fun d => ∑ i ∈ s, f i d) :=
  (IsBigO.sum h).congr_left (fun d => by simp [Finset.sum_apply])
theorem Sm.zero : Sm (fun _ => 0) := isBigO_zero _ _
theorem Sm.mul_bdd {f g : ℝ → ℝ} (hf : Sm f) (hg : (fun d => g d) =O[atTop] (fun _ : ℝ => (1 : ℝ))) :
    Sm (fun d => f d * g d) := by
  have := IsBigO.mul hf hg
  simpa [Sm] using this
theorem Sm.bdd_mul {f g : ℝ → ℝ} (hf : Sm f) (hg : (fun d => g d) =O[atTop] (fun _ : ℝ => (1 : ℝ))) :
    Sm (fun d => g d * f d) := by
  simpa [mul_comm] using Sm.mul_bdd hf hg


theorem Sm.of_gauss' {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (C d1 : ℝ)
    (h : ∀ d : ℝ, d1 ≤ d → 0 ≤ d → |f d| ≤ |C| * Real.exp (-κ * d ^ 2)) : Sm f := by
  obtain ⟨c, d0, hd0, hb⟩ := (Sm.gauss hκ |C|).exists_bound
  refine Sm.of_bound c (max d0 d1) fun d hd => (h d (le_trans (le_max_right _ _) hd) (by linarith [le_max_left d0 d1])).trans ?_
  have hd := le_trans (le_max_left _ _) hd
  have := hb d hd
  rwa [abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] at this

theorem Sm.of_gauss {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (C : ℝ)
    (h : ∀ d : ℝ, 0 ≤ d → |f d| ≤ |C| * Real.exp (-κ * d ^ 2)) : Sm f :=
  Sm.of_gauss' hκ C 0 fun d _ hd => h d hd

theorem exp_le_exp_of_le {κ κ' s : ℝ} (hκ : κ ≤ κ') (hs : 0 ≤ s) :
    Real.exp (-κ' * s) ≤ Real.exp (-κ * s) :=
  Real.exp_le_exp.2 (by nlinarith)

theorem norm_PA_ge {ds d : ℝ} (hds : 0 < ds) (hd : 0 ≤ d) {m : ℕ} {α β : Fin m × Fin 2} (h : α.1 ≠ β.1) :
    d ≤ ‖PA ds d m α - PA ds d m β‖ := norm_atom_sub_ge hds hd h _ _

theorem T_inter (B : SBasis) {ds : ℝ} (hds : 0 < ds) (m : ℕ) {α β : Fin m × Fin 2} (h : α.1 ≠ β.1) :
    Sm (fun d => Tat B ds d m α β) := by
  obtain ⟨K1, κ1, hK1, hκ1, h1⟩ := exists_kin_bound B
  obtain ⟨K2, κ2, hK2, hκ2, h2⟩ := chi_coulomb_bound B
  set κ := min κ1 κ2 with hκ
  have hκp : 0 < κ := lt_min hκ1 hκ2
  refine Sm.of_gauss hκp (K1 / 2 + 2 * m * K2) fun d hd => ?_
  have hn := norm_PA_ge hds hd (m := m) h
  have hsq : d ^ 2 ≤ ‖PA ds d m α - PA ds d m β‖ ^ 2 := pow_le_pow_left₀ hd hn 2
  have e1 : Real.exp (-κ1 * ‖PA ds d m α - PA ds d m β‖ ^ 2) ≤ Real.exp (-κ * d ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left κ1 κ2])
  have e2 : Real.exp (-κ2 * ‖PA ds d m α - PA ds d m β‖ ^ 2) ≤ Real.exp (-κ * d ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right κ1 κ2])
  have := abs_oneE_le (nuc := nuclei ds d m) (chi B (PA ds d m α)) (chi B (PA ds d m β))
    (K1 := K1 * Real.exp (-κ * d ^ 2)) (K2 := K2 * Real.exp (-κ * d ^ 2))
    ((h1 _ _).trans (mul_le_mul_of_nonneg_left e1 hK1.le))
    (fun N _ => (h2 _ _ _).trans (mul_le_mul_of_nonneg_left e2 hK2))
  unfold Tat
  refine this.trans ?_
  have hc := card_nuclei_le ds d m
  have hE := Real.exp_pos (-κ * d ^ 2)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ K1 / 2 + 2 * m * K2)]
  have : (nuclei ds d m).card * (K2 * Real.exp (-κ * d ^ 2)) ≤ 2 * m * (K2 * Real.exp (-κ * d ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith


theorem norm_intra_le {ds : ℝ} (hds : 0 ≤ ds) (d : ℝ) {m : ℕ} (r : Fin m) (a b : Fin 2) :
    ‖atom ds d r a - atom ds d r b‖ ≤ ds := by
  rw [norm_atom_sub]
  simp only [sub_self, zero_mul, zero_add, abs_mul]
  have : |((a.val : ℝ) - b.val)| ≤ 1 := by
    have ha : (a.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    have hb : (b.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp b.2
    rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val), (Nat.cast_nonneg b.val : (0:ℝ) ≤ b.val)]
  rw [abs_of_nonneg hds]; nlinarith

theorem coul_far (B : SBasis) {ds : ℝ} (hds : 0 < ds) : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, 0 < d → 2 * ds ≤ d →
    ∀ {m : ℕ} (r r' : Fin m) (a b a' : Fin 2), r ≠ r' →
      |∫ x, chi B (atom ds d r a) x * chi B (atom ds d r b) x / ‖x - atom ds d r' a'‖| ≤ K / d := by
  obtain ⟨K, hK, h⟩ := chi_coulomb_far B
  refine ⟨K, hK, fun d hd h2 m r r' a b a' hr => ?_⟩
  have hge := norm_atom_sub_ge hds hd.le hr a a'
  have hAA := norm_intra_le hds.le d r a b
  refine (h _ _ _ (by linarith) (by linarith)).trans ?_
  exact div_le_div_of_nonneg_left hK hd hge

theorem G_unif (B : SBasis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A A' C C' : R3),
    |∫ x : R3, ∫ y : R3, chi B A x * chi B A' x * chi B C y * chi B C' y / ‖x - y‖| ≤ K := by
  obtain ⟨K, κ, hK, hκ, h⟩ := chi2_bound B
  refine ⟨K, hK, fun A A' C C' => (h A A' C C').trans ?_⟩
  have e1 := Real.exp_le_one_iff.2 (show -κ * ‖A - A'‖ ^ 2 ≤ 0 by nlinarith [sq_nonneg ‖A - A'‖])
  have e2 := Real.exp_le_one_iff.2 (show -κ * ‖C - C'‖ ^ 2 ≤ 0 by nlinarith [sq_nonneg ‖C - C'‖])
  have := Real.exp_pos (-κ * ‖A - A'‖ ^ 2)
  have := Real.exp_pos (-κ * ‖C - C'‖ ^ 2)
  calc K * Real.exp (-κ * ‖A - A'‖ ^ 2) * Real.exp (-κ * ‖C - C'‖ ^ 2) ≤ K * 1 * 1 := by gcongr
    _ = K := by ring

theorem G_inter (B : SBasis) {ds : ℝ} (hds : 0 < ds) (m : ℕ) {α β γ δ : Fin m × Fin 2}
    (h : α.1 ≠ β.1 ∨ γ.1 ≠ δ.1) : Sm (fun d => Gat B ds d m α β γ δ) := by
  obtain ⟨K, κ, hK, hκ, hb⟩ := chi2_bound B
  refine Sm.of_gauss hκ K fun d hd => ?_
  unfold Gat
  refine (hb _ _ _ _).trans ?_
  have e1 := Real.exp_le_one_iff.2 (show -κ * ‖PA ds d m α - PA ds d m β‖ ^ 2 ≤ 0 by nlinarith [sq_nonneg ‖PA ds d m α - PA ds d m β‖])
  have e2 := Real.exp_le_one_iff.2 (show -κ * ‖PA ds d m γ - PA ds d m δ‖ ^ 2 ≤ 0 by nlinarith [sq_nonneg ‖PA ds d m γ - PA ds d m δ‖])
  have p1 := Real.exp_pos (-κ * ‖PA ds d m α - PA ds d m β‖ ^ 2)
  have p2 := Real.exp_pos (-κ * ‖PA ds d m γ - PA ds d m δ‖ ^ 2)
  rw [abs_of_nonneg hK]
  rcases h with h | h
  · have hn := norm_PA_ge hds hd (m := m) h
    have hsq : d ^ 2 ≤ ‖PA ds d m α - PA ds d m β‖ ^ 2 := pow_le_pow_left₀ hd hn 2
    have : Real.exp (-κ * ‖PA ds d m α - PA ds d m β‖ ^ 2) ≤ Real.exp (-κ * d ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc K * Real.exp (-κ * ‖PA ds d m α - PA ds d m β‖ ^ 2) * Real.exp (-κ * ‖PA ds d m γ - PA ds d m δ‖ ^ 2)
        ≤ K * Real.exp (-κ * d ^ 2) * 1 := by gcongr
      _ = _ := by ring
  · have hn := norm_PA_ge hds hd (m := m) h
    have hsq : d ^ 2 ≤ ‖PA ds d m γ - PA ds d m δ‖ ^ 2 := pow_le_pow_left₀ hd hn 2
    have : Real.exp (-κ * ‖PA ds d m γ - PA ds d m δ‖ ^ 2) ≤ Real.exp (-κ * d ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc K * Real.exp (-κ * ‖PA ds d m α - PA ds d m β‖ ^ 2) * Real.exp (-κ * ‖PA ds d m γ - PA ds d m δ‖ ^ 2)
        ≤ K * 1 * Real.exp (-κ * d ^ 2) := by gcongr
      _ = _ := by ring

theorem G_far (B : SBasis) {ds : ℝ} (hds : 0 < ds) (m : ℕ) {α β γ δ : Fin m × Fin 2}
    (h1 : α.1 = β.1) (h2 : γ.1 = δ.1) (h3 : α.1 ≠ γ.1) : Sm (fun d => Gat B ds d m α β γ δ) := by
  obtain ⟨K, hK, hb⟩ := chi2_far B
  refine Sm.of_bound K (max (4 * ds) 1) fun d hd => ?_
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd4 : 4 * ds ≤ d := le_trans (le_max_left _ _) hd
  have hge := norm_atom_sub_ge hds (by linarith : 0 ≤ d) h3 α.2 γ.2
  have hAA : ‖PA ds d m α - PA ds d m β‖ ≤ ds := by
    unfold PA; rw [h1]; exact norm_intra_le hds.le d _ _ _
  have hCC : ‖PA ds d m γ - PA ds d m δ‖ ≤ ds := by
    unfold PA; rw [h2]; exact norm_intra_le hds.le d _ _ _
  unfold Gat
  have hge' : d ≤ ‖PA ds d m α - PA ds d m γ‖ := hge
  refine (hb _ _ _ _ (by linarith) (by linarith)).trans ?_
  exact div_le_div_of_nonneg_left hK (by linarith) hge'


/-! ### coefficient vectors of the orbitals -/

/-- coefficients of the fragment MO `i` in the atomic basis of the whole chain -/
noncomputable def wv (B : SBasis) (ds : ℝ) (m : ℕ) (i : SpIdx m) : Fin m × Fin 2 → ℝ :=
  fun α => if α.1 = i.1 then wgt B ds i.2 α.2 else 0

theorem fragMO_orb (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) :
    fragMO B ds d i = orb B (PA ds d m) (wv B ds m i) := by
  funext x
  rw [fragMO_eq]
  unfold orb wv PA
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Löwdin correction coefficients -/
noncomputable def dv (B : SBasis) (ds d : ℝ) (m : ℕ) (i : SpIdx m) : Fin m × Fin 2 → ℝ :=
  fun α => ∑ j, (invSqrt (ovl B ds d m) - 1) i j * wv B ds m j α

theorem lowdin_orb (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) :
    lowdin B ds d i = orb B (PA ds d m) (fun α => wv B ds m i α + dv B ds d m i α) := by
  have key : ∀ α, wv B ds m i α + dv B ds d m i α = ∑ j, invSqrt (ovl B ds d m) i j * wv B ds m j α := by
    intro α
    unfold dv
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  funext x
  unfold lowdin
  simp_rw [fragMO_orb]
  unfold orb
  simp_rw [key, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
  ring


/-- uniform bound on the fragment-MO coefficients -/
noncomputable def Wb (B : SBasis) (ds : ℝ) : ℝ := 1 / Real.sqrt (2 * (1 - |sIntra B ds|))

theorem Wb_nonneg (B : SBasis) (ds : ℝ) : 0 ≤ Wb B ds := by unfold Wb; positivity

theorem abs_wv_le {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i : SpIdx m) (α : Fin m × Fin 2) :
    |wv B ds m i α| ≤ Wb B ds := by
  unfold wv
  split_ifs
  · exact abs_wgt_le hB hds.ne' _ _
  · simp [Wb_nonneg]

theorem dv_sm {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i : SpIdx m) (α : Fin m × Fin 2) :
    Sm (fun d => dv B ds d m i α) := by
  obtain ⟨K, κ, hK, hκ, h⟩ := invSqrt_ovl_close hB hds
  obtain ⟨d1, hd1⟩ := h m
  refine Sm.of_gauss' hκ ((2 * m) * (4 * m * K) * Wb B ds) d1 fun d h1 h0 => ?_
  obtain ⟨-, hent⟩ := hd1 d h1 h0
  unfold dv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hW := Wb_nonneg B ds
  have hE := Real.exp_pos (-κ * d ^ 2)
  calc ∑ j, |(invSqrt (ovl B ds d m) - 1) i j * wv B ds m j α|
      ≤ ∑ j : SpIdx m, (4 * m * (K * Real.exp (-κ * d ^ 2))) * Wb B ds := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hent i j) (abs_wv_le hB hds m j α) (abs_nonneg _) (by positivity)
    _ = (2 * m) * (4 * m * (K * Real.exp (-κ * d ^ 2))) * Wb B ds := by
        simp [Fintype.card_prod]; ring
    _ ≤ _ := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * m) (by positivity : (0:ℝ) ≤ 4 * m)) hK.le) hW]


/-! ### bounded functions and the Löwdin remainder -/

def Bd (f : ℝ → ℝ) : Prop := f =O[atTop] (fun _ : ℝ => (1 : ℝ))

theorem Bd.of_bound {f : ℝ → ℝ} (K : ℝ) (h : ∀ d, |f d| ≤ K) : Bd f :=
  IsBigO.of_bound K (Eventually.of_forall fun d => by simpa using h d)

theorem Bd.const (c : ℝ) : Bd (fun _ => c) := Bd.of_bound |c| fun _ => le_rfl

theorem Bd.add {f g : ℝ → ℝ} (hf : Bd f) (hg : Bd g) : Bd (fun d => f d + g d) := IsBigO.add hf hg

theorem Bd.mul {f g : ℝ → ℝ} (hf : Bd f) (hg : Bd g) : Bd (fun d => f d * g d) := by
  simpa [Bd] using IsBigO.mul hf hg

theorem Sm.bd {f : ℝ → ℝ} (h : Sm f) : Bd f :=
  IsBigO.trans h (tendsto_inv_atTop_zero.isBigO_one ℝ)

theorem Sm.mul_bd {f g : ℝ → ℝ} (hf : Sm f) (hg : Bd g) : Sm (fun d => f d * g d) := by
  simpa [Sm] using IsBigO.mul hf hg

theorem Sm.bd_mul {f g : ℝ → ℝ} (hf : Sm f) (hg : Bd g) : Sm (fun d => g d * f d) := by
  simpa [mul_comm] using Sm.mul_bd hf hg

theorem T_bd (B : SBasis) (ds : ℝ) (m : ℕ) (α β : Fin m × Fin 2) : Bd (fun d => Tat B ds d m α β) := by
  obtain ⟨K, -, h⟩ := T_unif B
  exact Bd.of_bound _ fun d => h ds d m α β

theorem G_bd (B : SBasis) (ds : ℝ) (m : ℕ) (α β γ δ : Fin m × Fin 2) :
    Bd (fun d => Gat B ds d m α β γ δ) := by
  obtain ⟨K, -, h⟩ := G_unif B
  exact Bd.of_bound _ fun d => h _ _ _ _

theorem rest_h {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i j : SpIdx m) :
    Sm (fun d => oneE (nuclei ds d m) (lowdin B ds d i) (lowdin B ds d j) -
      oneE (nuclei ds d m) (fragMO B ds d i) (fragMO B ds d j)) := by
  have e : (fun d => oneE (nuclei ds d m) (lowdin B ds d i) (lowdin B ds d j) -
      oneE (nuclei ds d m) (fragMO B ds d i) (fragMO B ds d j)) = fun d => ∑ α, ∑ β,
      (dv B ds d m i α * (wv B ds m j β + dv B ds d m j β) + wv B ds m i α * dv B ds d m j β) *
        Tat B ds d m α β := by
    funext d
    rw [lowdin_orb, lowdin_orb, fragMO_orb, fragMO_orb, oneE_orb, oneE_orb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold Tat; ring
  rw [e]
  refine Sm.sum _ fun α _ => Sm.sum _ fun β _ => ?_
  refine Sm.mul_bd (Sm.add ?_ ?_) (T_bd B ds m α β)
  · exact Sm.mul_bd (dv_sm hB hds m i α) ((Bd.const _).add (dv_sm hB hds m j β).bd)
  · exact Sm.bd_mul (dv_sm hB hds m j β) (Bd.const _)


theorem c_bd {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i : SpIdx m) (α : Fin m × Fin 2) :
    Bd (fun d => wv B ds m i α + dv B ds d m i α) :=
  (Bd.const _).add (dv_sm hB hds m i α).bd

theorem rest_g {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (p q r s : SpIdx m) :
    Sm (fun d => twoE (lowdin B ds d p) (lowdin B ds d q) (lowdin B ds d r) (lowdin B ds d s) -
      twoE (fragMO B ds d p) (fragMO B ds d q) (fragMO B ds d r) (fragMO B ds d s)) := by
  have e : (fun d => twoE (lowdin B ds d p) (lowdin B ds d q) (lowdin B ds d r) (lowdin B ds d s) -
      twoE (fragMO B ds d p) (fragMO B ds d q) (fragMO B ds d r) (fragMO B ds d s)) = fun d =>
      ∑ α, ∑ β, ∑ γ, ∑ δ,
      (dv B ds d m p α * ((wv B ds m q β + dv B ds d m q β) * (wv B ds m r γ + dv B ds d m r γ) *
          (wv B ds m s δ + dv B ds d m s δ)) +
        wv B ds m p α * dv B ds d m q β * ((wv B ds m r γ + dv B ds d m r γ) * (wv B ds m s δ + dv B ds d m s δ)) +
        wv B ds m p α * wv B ds m q β * dv B ds d m r γ * (wv B ds m s δ + dv B ds d m s δ) +
        wv B ds m p α * wv B ds m q β * wv B ds m r γ * dv B ds d m s δ) * Gat B ds d m α β γ δ := by
    funext d
    rw [lowdin_orb, lowdin_orb, lowdin_orb, lowdin_orb, fragMO_orb, fragMO_orb, fragMO_orb, fragMO_orb,
      twoE_orb, twoE_orb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    unfold Gat; ring
  rw [e]
  refine Sm.sum _ fun α _ => Sm.sum _ fun β _ => Sm.sum _ fun γ _ => Sm.sum _ fun δ _ => ?_
  have c2 := c_bd hB hds m q β
  have c3 := c_bd hB hds m r γ
  have c4 := c_bd hB hds m s δ
  have hG := G_bd B ds m α β γ δ
  refine Sm.mul_bd (Sm.add (Sm.add (Sm.add ?_ ?_) ?_) ?_) hG
  · exact Sm.mul_bd (dv_sm hB hds m p α) ((c2.mul c3).mul c4)
  · exact Sm.mul_bd (Sm.bd_mul (dv_sm hB hds m q β) (Bd.const _)) (c3.mul c4)
  · exact Sm.mul_bd (Sm.bd_mul (dv_sm hB hds m r γ) (Bd.const _)) c4
  · exact Sm.bd_mul (dv_sm hB hds m s δ) (Bd.const _)


/-! ### translation to the isolated molecule -/

theorem axisPt_add (x y : ℝ) : axisPt (x + y) = axisPt x + axisPt y := by
  ext i
  by_cases hi : i = 0 <;> simp [axisPt, hi]

theorem atom_eq (ds d : ℝ) {m : ℕ} (t : Fin m) (a : Fin 2) :
    atom ds d t a = atom ds 0 (0 : Fin 1) a + axisPt (t.val * (ds + d)) := by
  unfold atom
  rw [← axisPt_add]; congr 1; simp; ring

theorem fragMO_trans (B : SBasis) (ds d : ℝ) {m : ℕ} (t : Fin m) (o : Fin 2) :
    fragMO B ds d (t, o) = fun y => isoMO B ds o (y - axisPt (t.val * (ds + d))) := by
  funext y
  unfold isoMO fragMO
  simp only [atom_eq ds d t, chi_translate]

theorem nucT_eq (ds d : ℝ) {m : ℕ} (t : Fin m) :
    ({axisPt 0, axisPt ds} : Finset R3).image (· + axisPt (t.val * (ds + d))) =
      {atom ds d t 0, atom ds d t 1} := by
  rw [Finset.image_insert, Finset.image_singleton]
  have h0 : atom ds d t 0 = axisPt 0 + axisPt (t.val * (ds + d)) := by
    rw [atom_eq]; simp [atom]
  have h1 : atom ds d t 1 = axisPt ds + axisPt (t.val * (ds + d)) := by
    rw [atom_eq]; simp [atom]
  rw [h0, h1]

theorem hIso_eq (B : SBasis) (ds d : ℝ) {m : ℕ} (t : Fin m) (o o' : Fin 2) :
    hIsoCoef B ds o o' = oneE {atom ds d t 0, atom ds d t 1} (fragMO B ds d (t, o)) (fragMO B ds d (t, o')) := by
  rw [fragMO_trans, fragMO_trans, ← nucT_eq ds d t, oneE_translate]
  rfl

theorem gIso_eq (B : SBasis) (ds d : ℝ) {m : ℕ} (t : Fin m) (o1 o2 o3 o4 : Fin 2) :
    gIsoCoef B ds o1 o2 o3 o4 = twoE (fragMO B ds d (t, o1)) (fragMO B ds d (t, o2))
      (fragMO B ds d (t, o3)) (fragMO B ds d (t, o4)) := by
  rw [fragMO_trans, fragMO_trans, fragMO_trans, fragMO_trans, twoE_translate]
  rfl


/-! ### main parts -/

theorem coul_orb (B : SBasis) {ι : Type*} [Fintype ι] (P : ι → R3) (c c' : ι → ℝ) (N : R3) :
    ∫ x, orb B P c x * orb B P c' x / ‖x - N‖ =
      ∑ α, ∑ β, c α * c' β * ∫ x, chi B (P α) x * chi B (P β) x / ‖x - N‖ := by
  have hc : ∀ (x : R3), orb B P c x * orb B P c' x / ‖x - N‖ =
      ∑ α, ∑ β, c α * c' β * (chi B (P α) x * chi B (P β) x / ‖x - N‖) := by
    intro x
    unfold orb
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  simp_rw [hc]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ (fun β _ =>
      (integrable_chi_coulomb B (P α) (P β) N).const_mul _))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ (fun β _ => (integrable_chi_coulomb B (P α) (P β) N).const_mul _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul]

theorem oneE_sub_of_subset {nuc nuc' : Finset R3} (h : nuc' ⊆ nuc) (f g : R3 → ℝ) :
    oneE nuc f g - oneE nuc' f g = -∑ N ∈ nuc \ nuc', ∫ x, f x * g x / ‖x - N‖ := by
  unfold oneE
  rw [← Finset.sum_sdiff h]
  ring

theorem nucT_subset (ds d : ℝ) {m : ℕ} (t : Fin m) : ({atom ds d t 0, atom ds d t 1} : Finset R3) ⊆ nuclei ds d m := by
  intro N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  unfold nuclei
  rw [Finset.mem_image]
  rcases hN with rfl | rfl
  · exact ⟨(t, 0), Finset.mem_univ _, rfl⟩
  · exact ⟨(t, 1), Finset.mem_univ _, rfl⟩

theorem mem_sdiff_nucT {ds d : ℝ} {m : ℕ} {t : Fin m} {N : R3}
    (hN : N ∈ nuclei ds d m \ {atom ds d t 0, atom ds d t 1}) : ∃ (r' : Fin m) (a' : Fin 2), N = atom ds d r' a' ∧ r' ≠ t := by
  rw [Finset.mem_sdiff] at hN
  obtain ⟨h1, h2⟩ := hN
  unfold nuclei at h1
  rw [Finset.mem_image] at h1
  obtain ⟨⟨r', a'⟩, -, rfl⟩ := h1
  refine ⟨r', a', rfl, fun hr => h2 ?_⟩
  subst hr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases a'
  · left; rfl
  · right; rfl

theorem main_h_same {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (t : Fin m) (o o' : Fin 2) :
    Sm (fun d => oneE (nuclei ds d m) (fragMO B ds d (t, o)) (fragMO B ds d (t, o')) - hIsoCoef B ds o o') := by
  obtain ⟨K, hK, hf⟩ := coul_far B hds
  have hW := Wb_nonneg B ds
  refine Sm.of_bound (2 * m * ((2 * m) ^ 2 * Wb B ds ^ 2 * K)) (max (2 * ds) 1) fun d hd => ?_
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd2 : 2 * ds ≤ d := le_trans (le_max_left _ _) hd
  have hdp : 0 < d := by linarith
  rw [hIso_eq B ds d t o o', oneE_sub_of_subset (nucT_subset ds d t), abs_neg]
  have hJ : ∀ N ∈ nuclei ds d m \ {atom ds d t 0, atom ds d t 1},
      |∫ x, fragMO B ds d (t, o) x * fragMO B ds d (t, o') x / ‖x - N‖| ≤ (2 * m) ^ 2 * Wb B ds ^ 2 * K / d := by
    intro N hN
    obtain ⟨r', a', rfl, hr⟩ := mem_sdiff_nucT hN
    rw [fragMO_orb, fragMO_orb, coul_orb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ α, |∑ β, wv B ds m (t, o) α * wv B ds m (t, o') β *
          ∫ x, chi B (PA ds d m α) x * chi B (PA ds d m β) x / ‖x - atom ds d r' a'‖|
        ≤ ∑ α : Fin m × Fin 2, ∑ β : Fin m × Fin 2, Wb B ds ^ 2 * K / d := by
          refine Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun β _ => ?_
          by_cases hab : α.1 = t ∧ β.1 = t
          · obtain ⟨a, hα⟩ : ∃ q : Fin 2, α = (t, q) := ⟨α.2, Prod.ext hab.1 rfl⟩
            obtain ⟨b, hβ⟩ : ∃ q : Fin 2, β = (t, q) := ⟨β.2, Prod.ext hab.2 rfl⟩
            subst hα hβ
            rw [abs_mul, abs_mul]
            have h1 := abs_wv_le hB hds m (t, o) (t, a)
            have h2 := abs_wv_le hB hds m (t, o') (t, b)
            have h3 := hf d hdp hd2 t r' a b a' hr.symm
            unfold PA
            calc |wv B ds m (t, o) (t, a)| * |wv B ds m (t, o') (t, b)| *
                  |∫ x, chi B (atom ds d t a) x * chi B (atom ds d t b) x / ‖x - atom ds d r' a'‖|
                ≤ Wb B ds * Wb B ds * (K / d) := by gcongr
              _ = _ := by ring
          · have : wv B ds m (t, o) α * wv B ds m (t, o') β = 0 := by
              unfold wv
              by_cases h1 : α.1 = t
              · have h2 : ¬ β.1 = t := fun h2 => hab ⟨h1, h2⟩
                simp [h2]
              · simp [h1]
            rw [this]; simp
              [div_nonneg (mul_nonneg (sq_nonneg _) hK) hdp.le]
      _ = (2 * m) ^ 2 * Wb B ds ^ 2 * K / d := by
          simp [Fintype.card_prod]; ring
  calc |∑ N ∈ nuclei ds d m \ {atom ds d t 0, atom ds d t 1}, ∫ x, fragMO B ds d (t, o) x *
        fragMO B ds d (t, o') x / ‖x - N‖|
      ≤ ∑ N ∈ nuclei ds d m \ {atom ds d t 0, atom ds d t 1}, ((2 * m) ^ 2 * Wb B ds ^ 2 * K / d) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hJ)
    _ = ((nuclei ds d m \ {atom ds d t 0, atom ds d t 1}).card : ℝ) * ((2 * m) ^ 2 * Wb B ds ^ 2 * K / d) := by simp
    _ ≤ (2 * m) * ((2 * m) ^ 2 * Wb B ds ^ 2 * K / d) := by
        have hc : ((nuclei ds d m \ {atom ds d t 0, atom ds d t 1}).card : ℝ) ≤ 2 * m :=
          (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans (card_nuclei_le ds d m)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring


theorem main_h {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i j : SpIdx m) :
    Sm (fun d => oneE (nuclei ds d m) (fragMO B ds d i) (fragMO B ds d j) - hBlk B ds m i j) := by
  obtain ⟨t, o⟩ := i
  obtain ⟨t', o'⟩ := j
  by_cases ht : t = t'
  · subst ht
    simpa [hBlk] using main_h_same hB hds m t o o'
  · have e : (fun d => oneE (nuclei ds d m) (fragMO B ds d (t, o)) (fragMO B ds d (t', o')) -
        hBlk B ds m (t, o) (t', o')) = fun d => ∑ α, ∑ β, wv B ds m (t, o) α * wv B ds m (t', o') β *
          Tat B ds d m α β := by
      funext d
      simp only [hBlk, ht, ite_false, sub_zero]
      rw [fragMO_orb, fragMO_orb, oneE_orb]
      rfl
    rw [e]
    refine Sm.sum _ fun α _ => Sm.sum _ fun β _ => ?_
    by_cases hab : α.1 = t ∧ β.1 = t'
    · exact Sm.const_mul (T_inter B hds m (by rw [hab.1, hab.2]; exact ht)) _
    · have : wv B ds m (t, o) α * wv B ds m (t', o') β = 0 := by
        unfold wv
        by_cases h1 : α.1 = t
        · have h2 : ¬ β.1 = t' := fun h2 => hab ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      simp only [this, zero_mul]
      exact Sm.zero

theorem main_g {B : SBasis} (_hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (p q r s : SpIdx m) :
    Sm (fun d => twoE (fragMO B ds d p) (fragMO B ds d q) (fragMO B ds d r) (fragMO B ds d s) -
      gBlk B ds m p q r s) := by
  by_cases hall : p.1 = q.1 ∧ q.1 = r.1 ∧ r.1 = s.1
  · obtain ⟨t, o1⟩ := p
    obtain ⟨t2, o2⟩ := q
    obtain ⟨t3, o3⟩ := r
    obtain ⟨t4, o4⟩ := s
    obtain ⟨h1, h2, h3⟩ := hall
    simp only at h1 h2 h3
    subst h1 h2 h3
    have e : (fun d => twoE (fragMO B ds d (t, o1)) (fragMO B ds d (t, o2)) (fragMO B ds d (t, o3))
        (fragMO B ds d (t, o4)) - gBlk B ds m (t, o1) (t, o2) (t, o3) (t, o4)) = fun _ => 0 := by
      funext d
      simp only [gBlk, and_self, ite_true]
      rw [gIso_eq B ds d t]
      simp
    rw [e]; exact Sm.zero
  · have e : (fun d => twoE (fragMO B ds d p) (fragMO B ds d q) (fragMO B ds d r) (fragMO B ds d s) -
        gBlk B ds m p q r s) = fun d => ∑ α, ∑ β, ∑ γ, ∑ δ,
          (wv B ds m p α * wv B ds m q β * wv B ds m r γ * wv B ds m s δ) * Gat B ds d m α β γ δ := by
      funext d
      simp only [gBlk, hall, ite_false, sub_zero]
      rw [fragMO_orb, fragMO_orb, fragMO_orb, fragMO_orb, twoE_orb]
      rfl
    rw [e]
    refine Sm.sum _ fun α _ => Sm.sum _ fun β _ => Sm.sum _ fun γ _ => Sm.sum _ fun δ _ => ?_
    by_cases hab : α.1 = p.1 ∧ β.1 = q.1 ∧ γ.1 = r.1 ∧ δ.1 = s.1
    · obtain ⟨ha, hb, hc, hd⟩ := hab
      by_cases hx : α.1 ≠ β.1 ∨ γ.1 ≠ δ.1
      · exact Sm.const_mul (G_inter B hds m hx) _
      · rw [not_or, not_not, not_not] at hx
        obtain ⟨hx1, hx2⟩ := hx
        have hx3 : α.1 ≠ γ.1 := by
          intro h
          exact hall ⟨by rw [← ha, ← hb, hx1], by rw [← hb, ← hc, ← hx1, h], by rw [← hc, ← hd, hx2]⟩
        exact Sm.const_mul (G_far B hds m hx1 hx2 hx3) _
    · have : wv B ds m p α * wv B ds m q β * wv B ds m r γ * wv B ds m s δ = 0 := by
        unfold wv
        by_cases h1 : α.1 = p.1
        · by_cases h2 : β.1 = q.1
          · by_cases h3 : γ.1 = r.1
            · have h4 : ¬ δ.1 = s.1 := fun h4 => hab ⟨h1, h2, h3, h4⟩
              simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
      simp only [this, zero_mul]
      exact Sm.zero


theorem Sm.abs {f : ℝ → ℝ} (h : Sm f) : Sm (fun d => |f d|) := by
  have := IsBigO.norm_left h
  simpa [Sm, Real.norm_eq_abs] using this

theorem abs_le_sum_abs {ι : Type*} [Fintype ι] (F : ι → ℝ) (i : ι) : |F i| ≤ ∑ x, |F x| :=
  Finset.single_le_sum (f := fun x => |F x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem hChain_sm {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (i j : SpIdx m) :
    Sm (fun d => hChain B ds d m i j - hBlk B ds m i j) := by
  have := Sm.add (rest_h hB hds m i j) (main_h hB hds m i j)
  refine IsBigO.congr_left this (fun d => ?_)
  unfold hChain; ring

theorem gChain_sm {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (p q r s : SpIdx m) :
    Sm (fun d => gChain B ds d m p q r s - gBlk B ds m p q r s) := by
  have := Sm.add (rest_g hB hds m p q r s) (main_g hB hds m p q r s)
  refine IsBigO.congr_left this (fun d => ?_)
  unfold gChain; ring

/-- **coefficient asymptotics**: the Löwdin-basis integrals of the chain differ from those of the
isolated molecules (block diagonal) by `O(1/d)`, uniformly over all index tuples. -/
theorem coeff_asymptotics {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) :
    ∃ K d0 : ℝ, 0 ≤ K ∧ 0 < d0 ∧ ∀ d ≥ d0,
      (∀ i j : SpIdx m, |hChain B ds d m i j - hBlk B ds m i j| ≤ K / d) ∧
      (∀ p q r s : SpIdx m, |gChain B ds d m p q r s - gBlk B ds m p q r s| ≤ K / d) := by
  obtain ⟨c1, d1, hd1, h1⟩ := (Sm.sum (Finset.univ : Finset (SpIdx m × SpIdx m))
    (f := fun ij d => |hChain B ds d m ij.1 ij.2 - hBlk B ds m ij.1 ij.2|)
    (fun ij _ => (hChain_sm hB hds m ij.1 ij.2).abs)).exists_bound
  obtain ⟨c2, d2, hd2, h2⟩ := (Sm.sum (Finset.univ : Finset (SpIdx m × SpIdx m × SpIdx m × SpIdx m))
    (f := fun x d => |gChain B ds d m x.1 x.2.1 x.2.2.1 x.2.2.2 - gBlk B ds m x.1 x.2.1 x.2.2.1 x.2.2.2|)
    (fun x _ => (gChain_sm hB hds m x.1 x.2.1 x.2.2.1 x.2.2.2).abs)).exists_bound
  refine ⟨max (max c1 c2) 0, max d1 d2, le_max_right _ _, lt_max_of_lt_left hd1, fun d hd => ?_⟩
  have hdp : 0 < d := lt_of_lt_of_le hd1 (le_trans (le_max_left _ _) hd)
  have hK1 : c1 / d ≤ max (max c1 c2) 0 / d :=
    div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hdp.le
  have hK2 : c2 / d ≤ max (max c1 c2) 0 / d :=
    div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hdp.le
  constructor
  · intro i j
    have hb := h1 d (le_trans (le_max_left _ _) hd)
    have hs := abs_le_sum_abs (fun ij : SpIdx m × SpIdx m => hChain B ds d m ij.1 ij.2 - hBlk B ds m ij.1 ij.2) (i, j)
    exact hs.trans ((le_abs_self _).trans (hb.trans hK1))
  · intro p q r s
    have hb := h2 d (le_trans (le_max_right _ _) hd)
    have hs := abs_le_sum_abs (fun x : SpIdx m × SpIdx m × SpIdx m × SpIdx m =>
      gChain B ds d m x.1 x.2.1 x.2.2.1 x.2.2.2 - gBlk B ds m x.1 x.2.1 x.2.2.1 x.2.2.2) (p, q, r, s)
    exact hs.trans ((le_abs_self _).trans (hb.trans hK2))

end Coeff
end ASQCI.H2C.Mol
