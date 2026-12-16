import ASQCI.H2C.Mol.Gauss

/-!
# Overlap matrix of the fragment orbitals

Expresses the fragment MOs as explicit combinations of normalized atomic orbitals, proves their intra-molecular
orthonormality, and shows that the overlap matrix `ovl` is the identity up to Gaussian-small terms as `d_ℓ → ∞`.
-/
open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real
namespace ASQCI.H2C.Mol

theorem norm_axisPt (t : ℝ) : ‖axisPt t‖ = |t| := by
  simp [axisPt]

theorem axisPt_sub (s t : ℝ) : axisPt s - axisPt t = axisPt (s - t) := by
  ext i
  by_cases hi : i = 0 <;> simp [axisPt, hi]

theorem norm_atom_sub (ds d : ℝ) {m : ℕ} (r r' : Fin m) (a b : Fin 2) :
    ‖atom ds d r a - atom ds d r' b‖ =
      |((r.val : ℝ) - r'.val) * (ds + d) + ((a.val : ℝ) - b.val) * ds| := by
  unfold atom
  rw [axisPt_sub, norm_axisPt]; congr 1; ring

theorem norm_atom_sub_ge {ds d : ℝ} (hds : 0 < ds) (hd : 0 ≤ d) {m : ℕ} {r r' : Fin m} (h : r ≠ r')
    (a b : Fin 2) : d ≤ ‖atom ds d r a - atom ds d r' b‖ := by
  rw [norm_atom_sub]
  have h1 : (1 : ℝ) ≤ |(r.val : ℝ) - r'.val| := by
    have : r.val ≠ r'.val := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne this with h2 | h2
    · have : (r.val : ℝ) + 1 ≤ r'.val := by exact_mod_cast h2
      rw [abs_of_neg (by linarith)]; linarith
    · have : (r'.val : ℝ) + 1 ≤ r.val := by exact_mod_cast h2
      rw [abs_of_pos (by linarith)]; linarith
  have h2 : |((a.val : ℝ) - b.val) * ds| ≤ ds := by
    rw [abs_mul, abs_of_pos hds]
    have ha : (a.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    have hb : (b.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp b.2
    have : |(a.val : ℝ) - b.val| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val), (Nat.cast_nonneg b.val : (0:ℝ) ≤ b.val)]
    nlinarith
  have h3 : ds + d ≤ |((r.val : ℝ) - r'.val) * (ds + d)| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < ds + d)]; nlinarith
  have := abs_sub_abs_le_abs_sub (((r.val : ℝ) - r'.val) * (ds + d)) (-(((a.val : ℝ) - b.val) * ds))
  rw [abs_neg, sub_neg_eq_add] at this
  have e : ((r.val : ℝ) - r'.val) * (ds + d) + ((a.val : ℝ) - b.val) * ds =
      ((r.val : ℝ) - r'.val) * (ds + d) + ((a.val : ℝ) - b.val) * ds := rfl
  linarith [abs_nonneg (((a.val : ℝ) - b.val) * ds)]

theorem integral_chi_mul_congr (B : SBasis) {A A' C C' : R3} (h : ‖A - A'‖ = ‖C - C'‖) :
    ∫ x, chi B A x * chi B A' x = ∫ x, chi B C x * chi B C' x := by
  rw [integral_chi_mul, integral_chi_mul, integral_sfun_mul, integral_sfun_mul, h]


/-! ### fragment MOs as explicit combinations of normalized atomic orbitals -/

/-- coefficient of the atomic orbital `a ∈ {0,1}` in the fragment MO `o ∈ {B=0, A=1}` -/
noncomputable def wgt (B : SBasis) (ds : ℝ) (o a : Fin 2) : ℝ :=
  if o = 0 then 1 / Real.sqrt (2 * (1 + sIntra B ds))
  else (if a = 0 then 1 else -1) / Real.sqrt (2 * (1 - sIntra B ds))

theorem fragMO_eq (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) (x : R3) :
    fragMO B ds d i x = ∑ a : Fin 2, wgt B ds i.2 a * chi B (atom ds d i.1 a) x := by
  unfold fragMO wgt
  rw [Fin.sum_univ_two]
  split_ifs <;> simp_all <;> ring

/-- fragment MOs are finite combinations of the contracted Gaussians, with `d`-independent coefficients -/
theorem fragMO_gauss (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) (x : R3) :
    fragMO B ds d i x = ∑ a : Fin 2, ∑ k : Fin B.n,
      (wgt B ds i.2 a / Real.sqrt (∫ y, sfun B 0 y ^ 2) * B.c k) *
        Real.exp (-(B.α k) * ‖x - atom ds d i.1 a‖ ^ 2) := by
  rw [fragMO_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold chi sfun
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem abs_wgt_le {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : ds ≠ 0) (o a : Fin 2) :
    |wgt B ds o a| ≤ 1 / Real.sqrt (2 * (1 - |sIntra B ds|)) := by
  have hs := abs_sIntra_lt_one hB hds
  have hp : 0 < 1 - |sIntra B ds| := by linarith
  have hq : 0 < Real.sqrt (2 * (1 - |sIntra B ds|)) := Real.sqrt_pos.mpr (by linarith)
  unfold wgt
  have hle : Real.sqrt (2 * (1 - |sIntra B ds|)) ≤ Real.sqrt (2 * (1 + sIntra B ds)) :=
    Real.sqrt_le_sqrt (by linarith [neg_abs_le (sIntra B ds)])
  have hle' : Real.sqrt (2 * (1 - |sIntra B ds|)) ≤ Real.sqrt (2 * (1 - sIntra B ds)) :=
    Real.sqrt_le_sqrt (by linarith [le_abs_self (sIntra B ds)])
  have h1 : 1 / Real.sqrt (2 * (1 + sIntra B ds)) ≤ 1 / Real.sqrt (2 * (1 - |sIntra B ds|)) :=
    one_div_le_one_div_of_le hq hle
  have h2 : 1 / Real.sqrt (2 * (1 - sIntra B ds)) ≤ 1 / Real.sqrt (2 * (1 - |sIntra B ds|)) :=
    one_div_le_one_div_of_le hq hle'
  have p1 : 0 < Real.sqrt (2 * (1 + sIntra B ds)) := lt_of_lt_of_le hq hle
  have p2 : 0 < Real.sqrt (2 * (1 - sIntra B ds)) := lt_of_lt_of_le hq hle'
  by_cases ho : o = 0
  · simp only [ho, ite_true]
    rwa [abs_of_pos (one_div_pos.mpr p1)]
  · simp only [ho, ite_false]
    by_cases ha : a = 0
    · simp only [ha, ite_true]
      rwa [abs_of_pos (one_div_pos.mpr p2)]
    · simp only [ha, ite_false]
      rw [abs_div, abs_of_pos p2]; simpa using h2

/-! ### overlap matrix -/

theorem integrable_chi_mul (B : SBasis) (A A' : R3) : Integrable (fun x => chi B A x * chi B A' x) := by
  have : ∀ x, chi B A x * chi B A' x = (sfun B A x * sfun B A' x) / ∫ x, sfun B 0 x ^ 2 := by
    intro x
    unfold chi
    rw [div_mul_div_comm, Real.mul_self_sqrt (integral_nonneg fun y => sq_nonneg _)]
  simp_rw [this]
  exact (integrable_sfun_mul B A A').div_const _

theorem ovl_eq (B : SBasis) (ds d : ℝ) {m : ℕ} (i j : SpIdx m) :
    ovl B ds d m i j = ∑ a : Fin 2, ∑ b : Fin 2, wgt B ds i.2 a * wgt B ds j.2 b *
      ∫ x, chi B (atom ds d i.1 a) x * chi B (atom ds d j.1 b) x := by
  unfold ovl
  simp_rw [fragMO_eq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← integral_const_mul]; congr 1; ext x; ring
    · have := (integrable_chi_mul B (atom ds d i.1 a) (atom ds d j.1 b)).const_mul
        (wgt B ds i.2 a * wgt B ds j.2 b)
      exact this.congr (Filter.Eventually.of_forall fun x => by simp; ring)
  · have := (integrable_chi_mul B (atom ds d i.1 a) (atom ds d j.1 b)).const_mul
        (wgt B ds i.2 a * wgt B ds j.2 b)
    exact this.congr (Filter.Eventually.of_forall fun x => by simp; ring)


/-! ### intra-molecular orthonormality -/

theorem chi_intra {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (d : ℝ) {m : ℕ} (r : Fin m)
    (a b : Fin 2) :
    ∫ x, chi B (atom ds d r a) x * chi B (atom ds d r b) x = if a = b then 1 else sIntra B ds := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    simpa [sq] using integral_chi_sq hB (atom ds d r a)
  · simp only [hab, ite_false]
    unfold sIntra
    apply integral_chi_mul_congr
    rw [norm_atom_sub, zero_sub, norm_neg, norm_axisPt, abs_of_pos hds]
    have : ((a.val : ℝ) - b.val) = 1 ∨ ((a.val : ℝ) - b.val) = -1 := by
      fin_cases a <;> fin_cases b <;> simp_all
    rcases this with h | h <;> simp [h, abs_of_pos hds]

theorem ovl_intra {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (d : ℝ) {m : ℕ} (r : Fin m)
    (o o' : Fin 2) : ovl B ds d m (r, o) (r, o') = if o = o' then 1 else 0 := by
  have hs := abs_sIntra_lt_one hB hds.ne'
  have h1 : 0 < 1 + sIntra B ds := by linarith [neg_abs_le (sIntra B ds)]
  have h2 : 0 < 1 - sIntra B ds := by linarith [le_abs_self (sIntra B ds)]
  have hu : Real.sqrt (2 * (1 + sIntra B ds)) * Real.sqrt (2 * (1 + sIntra B ds)) = 2 * (1 + sIntra B ds) :=
    Real.mul_self_sqrt (by linarith)
  have hv : Real.sqrt (2 * (1 - sIntra B ds)) * Real.sqrt (2 * (1 - sIntra B ds)) = 2 * (1 - sIntra B ds) :=
    Real.mul_self_sqrt (by linarith)
  have hu0 : 0 < Real.sqrt (2 * (1 + sIntra B ds)) := Real.sqrt_pos.mpr (by linarith)
  have hv0 : 0 < Real.sqrt (2 * (1 - sIntra B ds)) := Real.sqrt_pos.mpr (by linarith)
  rw [ovl_eq]
  simp only [Fin.sum_univ_two, chi_intra hB hds]
  unfold wgt
  generalize Real.sqrt (2 * (1 + sIntra B ds)) = u at *
  generalize Real.sqrt (2 * (1 - sIntra B ds)) = v at *
  fin_cases o <;> fin_cases o' <;> simp <;> field_simp <;> nlinarith

/-! ### inter-molecular smallness -/

theorem ovl_inter {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ (d : ℝ), 0 ≤ d → ∀ {m : ℕ} (i j : SpIdx m), i.1 ≠ j.1 →
      |ovl B ds d m i j| ≤ K * Real.exp (-κ * d ^ 2) := by
  obtain ⟨K0, κ, hK0, hκ, hb⟩ := exists_overlap_bound B
  set W := 1 / Real.sqrt (2 * (1 - |sIntra B ds|)) with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨4 * W ^ 2 * K0 + 1, κ, by positivity, hκ, fun d hd m i j hij => ?_⟩
  rw [ovl_eq]
  have hterm : ∀ a b : Fin 2, |wgt B ds i.2 a * wgt B ds j.2 b *
      ∫ x, chi B (atom ds d i.1 a) x * chi B (atom ds d j.1 b) x| ≤ W ^ 2 * (K0 * Real.exp (-κ * d ^ 2)) := by
    intro a b
    rw [abs_mul, abs_mul]
    have h1 := abs_wgt_le hB hds.ne' i.2 a
    have h2 := abs_wgt_le hB hds.ne' j.2 b
    have h3 := hb (atom ds d i.1 a) (atom ds d j.1 b)
    have h4 : K0 * Real.exp (-κ * ‖atom ds d i.1 a - atom ds d j.1 b‖ ^ 2) ≤ K0 * Real.exp (-κ * d ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0.le
      have := norm_atom_sub_ge hds hd hij a b
      have h5 := pow_le_pow_left₀ hd this 2
      nlinarith
    calc |wgt B ds i.2 a| * |wgt B ds j.2 b| * |∫ x, chi B (atom ds d i.1 a) x * chi B (atom ds d j.1 b) x|
        ≤ W * W * (K0 * Real.exp (-κ * d ^ 2)) := by gcongr; exact h3.trans h4
      _ = _ := by ring
  have hsum : |∑ a : Fin 2, ∑ b : Fin 2, wgt B ds i.2 a * wgt B ds j.2 b *
      ∫ x, chi B (atom ds d i.1 a) x * chi B (atom ds d j.1 b) x| ≤
      4 * (W ^ 2 * (K0 * Real.exp (-κ * d ^ 2))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Fin.sum_univ_two]
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  refine hsum.trans ?_
  have := Real.exp_pos (-κ * d ^ 2)
  nlinarith [mul_nonneg (sq_nonneg W) hK0.le]

/-! ### operator norm -/

theorem opNorm_le_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i j, |E i j| ≤ ε) (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin E v‖ ≤ Fintype.card ι * ε * ‖v‖ := by
  have h1 : (open scoped Matrix.Norms.Elementwise in ‖E‖) ≤ ε :=
    (Matrix.norm_le_iff hε).2 fun i j => by simpa using h i j
  have h2 := Matrix.l2_opNorm_le_sqrt_card_mul_norm E
  have h3 : ‖Matrix.toEuclideanLin E v‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖E‖) * ‖v‖ :=
    Matrix.l2_opNorm_mulVec E v
  have h4 : √(Fintype.card ι * Fintype.card ι : ℝ) = Fintype.card ι := by
    rw [Real.sqrt_mul_self (by positivity)]
  rw [h4] at h2
  calc ‖Matrix.toEuclideanLin E v‖ ≤ _ := h3
    _ ≤ (Fintype.card ι * ε) * ‖v‖ := by
      gcongr
      exact h2.trans (by gcongr)


/-- **Overlap of the fragment MOs is the identity up to Gaussian-small terms.**
For a non-degenerate contraction and `ds > 0` there are `K, κ > 0` (depending only on `B`, `ds`) such that for all
`d ≥ 0` and all chain lengths `m`: `ovl = 1 + E`, `E` vanishes within a molecule, `|E_ij| ≤ K e^{-κ d²}`
between molecules, and `‖E v‖ ≤ 2 m K e^{-κ d²} ‖v‖`. -/
theorem ovl_close {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ (d : ℝ), 0 ≤ d → ∀ (m : ℕ),
      (∀ i j : SpIdx m, i.1 = j.1 → ovl B ds d m i j = if i = j then 1 else 0) ∧
      (∀ i j : SpIdx m, |(ovl B ds d m - 1) i j| ≤ K * Real.exp (-κ * d ^ 2)) ∧
      (∀ v : EuclideanSpace ℝ (SpIdx m),
        ‖Matrix.toEuclideanLin (ovl B ds d m - 1) v‖ ≤ 2 * m * (K * Real.exp (-κ * d ^ 2)) * ‖v‖) := by
  obtain ⟨K, κ, hK, hκ, hb⟩ := ovl_inter hB hds
  refine ⟨K, κ, hK, hκ, fun d hd m => ?_⟩
  have hintra : ∀ i j : SpIdx m, i.1 = j.1 → ovl B ds d m i j = if i = j then 1 else 0 := by
    rintro ⟨r, o⟩ ⟨r', o'⟩ h
    simp only at h
    subst h
    rw [ovl_intra hB hds]
    simp
  have hent : ∀ i j : SpIdx m, |(ovl B ds d m - 1) i j| ≤ K * Real.exp (-κ * d ^ 2) := by
    intro i j
    have hpos : 0 ≤ K * Real.exp (-κ * d ^ 2) := by positivity
    by_cases h : i.1 = j.1
    · rw [Matrix.sub_apply, hintra i j h, Matrix.one_apply]; split_ifs <;> simpa using hpos
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (fun e => h (by rw [e])), sub_zero]
      exact hb d hd i j h
  refine ⟨hintra, hent, fun v => ?_⟩
  have := opNorm_le_of_entries (ovl B ds d m - 1) (by positivity) hent v
  simpa [Fintype.card_prod, mul_comm, mul_assoc, mul_left_comm] using this

/-- explicit `d`-independent coefficient bound for the Gaussian expansion `fragMO_gauss` -/
theorem fragMO_coeff_bound {B : SBasis} (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (o a : Fin 2) (k : Fin B.n),
      |wgt B ds o a / Real.sqrt (∫ y, sfun B 0 y ^ 2) * B.c k| ≤ Cc := by
  refine ⟨(1 / Real.sqrt (2 * (1 - |sIntra B ds|))) / Real.sqrt (∫ y, sfun B 0 y ^ 2) *
    ∑ k, |B.c k|, by positivity, fun o a k => ?_⟩
  have h1 := abs_wgt_le hB hds.ne' o a
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk : |B.c k| ≤ ∑ k, |B.c k| :=
    Finset.single_le_sum (f := fun k => |B.c k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  gcongr

end ASQCI.H2C.Mol
