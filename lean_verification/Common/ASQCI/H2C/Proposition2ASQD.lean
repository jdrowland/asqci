import ASQCI.H2C.Proposition2
import ASQCI.Advantage.NoiselessRecovery

/-! # Proposition 2: the Corollary 2 (ASQD) part

With noiseless sampling every shot is valid, so configuration recovery leaves the samples unchanged and the
advantage condition and conclusion of Corollary 2 follow from those of Theorem 2 (`prop2_closed`). -/

open scoped InnerProductSpace ComplexOrder
open Finset Filter ASQCI.Adapt ASQCI.Advantage.Recovery ASQCI.Advantage.Corollary2

namespace ASQCI
namespace H2C

theorem prop2_closed_asqd {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
    (chem : H2Chem h EB EA J Dl w)
    {Vn : ℕ → ℝ → ℝ} (hV : ∀ m, Tendsto (Vn m) atTop (nhds 0)) (hVn : ∀ m d, 0 ≤ Vn m d) :
    ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∀ d ≥ D,
      ∀ (P : Setting (Cfg m)) [Nontrivial (Cfg m)] (c : ℝ),
        (∀ v : EuclideanSpace ℂ (Cfg m),
          ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ Vn m d * ‖v‖) →
      ∀ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 → GlobalOpt R →
      ∀ (M : Shots.ShotModel (Cfg m) (Fin (m + 1))),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) →
        (∀ i : Fin (m + 1), M.P i none = 0) →
      -- any ASQD recovery schemes, pooled and single-circuit (Sec. 2.2: recovery acts on invalid bitstrings)
      ∀ {Ωr : Type} [Fintype Ωr] (πr : FinProb Ωr) (A : Scheme (Cfg m) (alloc EB EA J Dl w m) (S0 m) Ωr)
        {Ωs : Fin (m + 1) → Type} [∀ j, Fintype (Ωs j)] (πs : ∀ j, FinProb (Ωs j))
        (B : ∀ j, Scheme (Cfg m) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (S0 m) (Ωs j)),
      -- the advantage condition of Corollary 2 ...
      P.width * Momit P (joint M _ πr) (fun x => A.set x.1 x.2)
        < P.gap * Finset.univ.inf' Finset.univ_nonempty
            (fun j => Momit P (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j))
              (fun x => (B j).set x.1 x.2)) ∧
      -- ... and its conclusion
      (joint M _ πr).E (fun x => ES P.H (A.set x.1 x.2))
        < Finset.univ.inf' Finset.univ_nonempty
            (fun j => (joint (M.single j) (fun _ : Unit => ∑ i, alloc EB EA J Dl w m i) (πs j)).E
              (fun x => ES P.H ((B j).set x.1 x.2))) := by
  intro m hm
  obtain ⟨D, hD⟩ := (prop2_closed chem hV hVn).2 m hm
  refine ⟨D, fun d hd P _ c hc Λ R hR0 hG M hM hMn => ?_⟩
  intro Ωr _ πr A Ωs _ πs B
  have h1 := (hD d hd P c hc Λ R hR0 hG M hM hMn).1
  refine corollary2_of_noiseless P M _ hMn (Finset.singleton_nonempty _) πr A πs B ?_
  intro j
  refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ P.gap_pos.le)
  exact Finset.inf'_le _ (Finset.mem_univ j)

end H2C
end ASQCI
