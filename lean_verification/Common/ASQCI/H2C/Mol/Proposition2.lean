import ASQCI.H2C.Mol.Model
import ASQCI.H2C.Mol.Gauss
import ASQCI.H2C.Mol.VBound
import ASQCI.H2C.Mol.STO3G
import ASQCI.H2C.Proposition2ASQD

/-!
# Proposition 2 for the molecular H₂ chain

Combines `V_bound` (`‖V_m(d_ℓ)‖ = O(1/d_ℓ)`, `H2C/Mol/VBound.lean`) with the abstract `prop2_closed` and
`prop2_closed_asqd` to obtain `prop2_molecular` and `prop2_molecular_asqd` for an arbitrary non-degenerate contracted
s-type basis, and `prop2_sto3g`, `prop2_sto3g_asqd` for STO-3G hydrogen at `d_s = 1.3 Å`. No hypothesis on `V_m` is needed.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Filter ASQCI.Adapt ASQCI.Advantage.Recovery ASQCI.Advantage.Corollary2

namespace ASQCI
namespace H2C
namespace Mol

/-- shifted, monotone-free bound function from `V_bound` -/
private noncomputable def Vn' (B : SBasis) (_hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (d : ℝ) : ℝ :=
  if h : 1 ≤ m then (V_bound B hds m h).choose / max d (V_bound B hds m h).choose_spec.choose else 0

private lemma Vn'_nonneg (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (d : ℝ) :
    0 ≤ Vn' B hB hds m d := by
  unfold Vn'
  split_ifs with h
  · obtain ⟨hC, hd0, _⟩ := (V_bound B hds m h).choose_spec.choose_spec
    exact div_nonneg hC (le_trans hd0.le (le_max_right _ _))
  · exact le_rfl

private lemma Vn'_tendsto (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) :
    Tendsto (Vn' B hB hds m) atTop (nhds 0) := by
  unfold Vn'
  by_cases h : 1 ≤ m
  · simp only [h, dite_true]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun d => le_max_left _ _) tendsto_id)
  · simp only [h, dite_false]
    exact tendsto_const_nhds

private lemma Vn'_bound (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (hm : 1 ≤ m) {d : ℝ}
    (hd : (V_bound B hds m hm).choose_spec.choose ≤ d) (v : EuclideanSpace ℂ (Cfg m)) :
    ‖Matrix.toEuclideanLin (HChain B ds d m - H0 (hIso B ds)) v‖ ≤ Vn' B hB hds m d * ‖v‖ := by
  have := (V_bound B hds m hm).choose_spec.choose_spec.2.2 d hd v
  unfold Vn'
  rw [dite_eq_left hm, max_eq_left hd]
  exact this

private lemma Vn'_hc (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (hm : 1 ≤ m) {d : ℝ}
    (hd : (V_bound B hds m hm).choose_spec.choose ≤ d) (P : Setting (Cfg m)) (c : ℝ)
    (hP : P.H = HChain B ds d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) (v : EuclideanSpace ℂ (Cfg m)) :
    ‖Matrix.toEuclideanLin (P.H - H0 (hIso B ds) - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖
      ≤ Vn' B hB hds m d * ‖v‖ := by
  have : P.H - H0 (hIso B ds) - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) = HChain B ds d m - H0 (hIso B ds) := by
    rw [hP]; abel
  rw [this]
  exact Vn'_bound B hB hds m hm hd v

/-- **Proposition 2 for the molecular H₂ chain** (Theorem 2 part). No hypothesis on `V_m`. -/
theorem prop2_molecular (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) {EB EA J Dl w : ℝ}
    (chem : H2Chem (hIso B ds) EB EA J Dl w) :
    Asymptotics.IsBigO atTop (fun m : ℕ => (Ntot EB EA J Dl w m : ℝ))
      (fun m : ℕ => (2 : ℝ) ^ m * ((m : ℝ) + Real.log m)) ∧
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      -- the chain Hamiltonian at separation `d_ℓ = d`, plus any constant (e.g. nuclear repulsion)
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        P.H = HChain B ds d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) →
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      P.width * Shots.Mpool M (alloc EB EA J Dl w m) (S0 m) P.mu
        < P.gap * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, alloc EB EA J Dl w m i)) ∧
      Shots.expect M (alloc EB EA J Dl w m) (fun ω => ES P.H (Shots.retained (S0 m) ω))
        < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            Shots.expect (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i)
              (fun ω => ES P.H (Shots.retained (S0 m) ω))) := by
  refine ⟨(prop2_closed chem (Vn'_tendsto B hB hds) (Vn'_nonneg B hB hds)).1, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨D, hD⟩ := (prop2_closed chem (Vn'_tendsto B hB hds) (Vn'_nonneg B hB hds)).2 m hm
  refine ⟨max D (V_bound B hds m hm1).choose_spec.choose, fun d hd P _ c hP Λ R hR0 hG M hM hMn => ?_⟩
  exact hD d (le_trans (le_max_left _ _) hd) P c
    (Vn'_hc B hB hds m hm1 (le_trans (le_max_right _ _) hd) P c hP) Λ R hR0 hG M hM hMn

/-- **Proposition 2 for the molecular H₂ chain** (Corollary 2 part). -/
theorem prop2_molecular_asqd (B : SBasis) (hB : B.NonDeg) {ds : ℝ} (hds : 0 < ds) {EB EA J Dl w : ℝ}
    (chem : H2Chem (hIso B ds) EB EA J Dl w) :
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        P.H = HChain B ds d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) →
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      ∀ {Ωr : Type} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme (Cfg m) (alloc EB EA J Dl w m) (S0 m) Ωr)
        {Ωs : Fin (m + 1) → Type} [∀ j, Fintype (Ωs j)] (πs : ∀ j, FinProb (Ωs j))
        (Bs : ∀ j, Scheme (Cfg m) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (S0 m) (Ωs j)),
      P.width * Momit P (joint M _ πr) (fun x => A.set x.1 x.2)
        < P.gap * Finset.univ.inf' Finset.univ_nonempty
            (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j))
              (fun x => (Bs j).set x.1 x.2)) ∧
      (joint M _ πr).E (fun x => ES P.H (A.set x.1 x.2))
        < Finset.univ.inf' Finset.univ_nonempty
            (fun j => (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j)).E
              (fun x => ES P.H ((Bs j).set x.1 x.2))) := by
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨D, hD⟩ := prop2_closed_asqd chem (Vn'_tendsto B hB hds) (Vn'_nonneg B hB hds) m hm
  refine ⟨max D (V_bound B hds m hm1).choose_spec.choose, fun d hd P _ c hP Λ R hR0 hG M hM hMn => ?_⟩
  intro Ωr _ πr A Ωs _ πs Bs
  exact hD d (le_trans (le_max_left _ _) hd) P c
    (Vn'_hc B hB hds m hm1 (le_trans (le_max_right _ _) hd) P c hP) Λ R hR0 hG M hM hMn πr A πs Bs

/-- the STO-3G hydrogen contraction does not cancel (`sfun sto3gH 0 0 = Σ c_k > 0`) -/
theorem sto3gNonDeg : sto3gH.NonDeg := by
  refine ⟨0, ?_⟩
  have hpos : ∀ k : Fin 3, 0 < sto3gH.c k := by
    intro k
    have h1 : (0 : ℝ) < 2 * sto3gAlpha k / Real.pi := by
      have := Real.pi_pos
      have : 0 < sto3gAlpha k := by fin_cases k <;> norm_num [sto3gAlpha]
      positivity
    have h2 := Real.rpow_pos_of_pos h1 ((3 : ℝ) / 4)
    have h3 : 0 < sto3gD k := by fin_cases k <;> norm_num [sto3gD]
    exact mul_pos h3 h2
  have : 0 < sfun sto3gH 0 0 := by
    unfold sfun
    exact Finset.sum_pos (fun (k : Fin 3) _ => mul_pos (hpos k) (Real.exp_pos _)) ⟨(⟨0, by decide⟩ : Fin 3), Finset.mem_univ _⟩
  exact this.ne'

/-- **Proposition 2 for the molecular H₂ chain** (Theorem 2 part). No hypothesis on `V_m`. -/
theorem prop2_sto3g {EB EA J Dl w : ℝ}
    (chem : H2Chem (hIso sto3gH dsH2) EB EA J Dl w) :
    Asymptotics.IsBigO atTop (fun m : ℕ => (Ntot EB EA J Dl w m : ℝ))
      (fun m : ℕ => (2 : ℝ) ^ m * ((m : ℝ) + Real.log m)) ∧
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      -- the chain Hamiltonian at separation `d_ℓ = d`, plus any constant (e.g. nuclear repulsion)
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        P.H = HChain sto3gH dsH2 d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) →
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      P.width * Shots.Mpool M (alloc EB EA J Dl w m) (S0 m) P.mu
        < P.gap * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, alloc EB EA J Dl w m i)) ∧
      Shots.expect M (alloc EB EA J Dl w m) (fun ω => ES P.H (Shots.retained (S0 m) ω))
        < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) =>
            Shots.expect (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i)
              (fun ω => ES P.H (Shots.retained (S0 m) ω))) := by
  exact prop2_molecular sto3gH sto3gNonDeg dsH2_pos chem

/-- **Proposition 2 for the molecular H₂ chain** (Corollary 2 part). -/
theorem prop2_sto3g_asqd {EB EA J Dl w : ℝ}
    (chem : H2Chem (hIso sto3gH dsH2) EB EA J Dl w) :
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        P.H = HChain sto3gH dsH2 d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) →
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      ∀ {Ωr : Type} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme (Cfg m) (alloc EB EA J Dl w m) (S0 m) Ωr)
        {Ωs : Fin (m + 1) → Type} [∀ j, Fintype (Ωs j)] (πs : ∀ j, FinProb (Ωs j))
        (Bs : ∀ j, Scheme (Cfg m) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (S0 m) (Ωs j)),
      P.width * Momit P (joint M _ πr) (fun x => A.set x.1 x.2)
        < P.gap * Finset.univ.inf' Finset.univ_nonempty
            (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j))
              (fun x => (Bs j).set x.1 x.2)) ∧
      (joint M _ πr).E (fun x => ES P.H (A.set x.1 x.2))
        < Finset.univ.inf' Finset.univ_nonempty
            (fun j => (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j)).E
              (fun x => ES P.H ((Bs j).set x.1 x.2))) := by
  exact prop2_molecular_asqd sto3gH sto3gNonDeg dsH2_pos chem

end Mol
end H2C
end ASQCI
