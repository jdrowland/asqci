import ASQCI.Star.Prop1
import ASQCI.Advantage.NoiselessRecovery

/-! # Proposition 1: the Corollary 2 (ASQD) part

With noiseless sampling every shot is valid, so configuration recovery leaves the samples unchanged and the
advantage condition and conclusion of Corollary 2 follow from those of Theorem 2 (`prop1`). -/

open Finset

namespace ASQCI
namespace StarProp1
open StarModel Advantage.Recovery Advantage.Corollary2

theorem prop1_asqd {p : ℕ} {σ : Fin p → Cfg p → ℝ} (hσ : SignOK σ) (hp : 2 ≤ p) (P : Setting (Cfg p))
    (hP : P.H = starH σ)
    (M : Shots.ShotModel (Cfg p) (Fin p))
    (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ)
    (h0 : s 0 = StarAdapt.e0)
    (hsel : ∀ j < p, (sel j).1 < (sel j).2 ∧ (sel j).2 ≤ p ∧
      ∀ i k, i < k → k ≤ p → |StarAdapt.grad p i k (s j)| ≤ |StarAdapt.grad p (sel j).1 (sel j).2 (s j)|)
    (hopt : ∀ j < p, StarAdapt.IsGlobalOpt p sel (j+1) (s (j+1)))
    (hq_leaf : ∀ (j ℓ : Fin p), Shots.q M j (eL ℓ) = (s (j.val+1) (ℓ.val+1)) ^ 2)
    (hq_out : ∀ (j : Fin p) (z : Cfg p), Qn z ≠ 1 → Shots.q M j z = 0)
    (hM : ∀ j, M.P j none = 0)
    (N : ℕ) (hN : 2560 * (p:ℝ) ^ 2 * Real.log (8192 * (p:ℝ) ^ 5) ≤ N)
    {Ωr : Type} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme (Cfg p) (fun _ : Fin p => N) {e0} Ωr)
    {Ωs : Fin p → Type} [∀ j, Fintype (Ωs j)] (πs : ∀ j, FinProb (Ωs j))
    (B : ∀ j, Scheme (Cfg p) (fun _ : Unit => ∑ _i : Fin p, N) {e0} (Ωs j)) :
    P.width * Momit P (joint M _ πr) (fun x => A.set x.1 x.2)
      < P.gap * Finset.univ.inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin p)).Nonempty)
          (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ _i : Fin p, N) (πs j))
            (fun x => (B j).set x.1 x.2)) ∧
    (joint M _ πr).E (fun x => ES P.H (A.set x.1 x.2))
      < Finset.univ.inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin p)).Nonempty)
          (fun j => (joint (M.single j) (fun _ : Unit => ∑ _i : Fin p, N) (πs j)).E
            (fun x => ES P.H ((B j).set x.1 x.2))) := by
  have hne : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hsum : (∑ _i : Fin p, N) = p * N := by simp
  obtain ⟨-, h2, -⟩ := prop1 hσ hp P hP M s sel h0 hsel hopt hq_leaf hq_out N hN
  refine corollary2_of_noiseless P M (fun _ => N) hM (Finset.singleton_nonempty _) πr A πs B ?_
  intro j
  obtain ⟨hpos, hle⟩ := h2 j
  rw [hsum]
  have hg := P.gap_pos
  have : 0 < P.gap * ∑ z ∈ ({(e0 : Cfg p)} : Finset (Cfg p))ᶜ, P.mu z * (1 - Shots.q M j z) ^ (p * N) :=
    mul_pos hg hpos
  linarith

end StarProp1
end ASQCI
