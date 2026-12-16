# Corollary 1 (ASQD convergence)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{thm:adapt-sqd-convergence}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: 2c7595d7826925cb78c3f0c261625a2aa30be4d390ea34b766c465926313984b`

```latex
\begin{corollary}[ASQD convergence]
\label{thm:adapt-sqd-convergence}
Under the assumptions of
Theorem~\ref{thm:adapt-qsci-convergence}, ASQD satisfies
\begin{equation}
    \mathbb{E} [E_p^{\mathrm{ASQD}}-E_0]
    = O\!\left(e^{-cp}+\frac{1}{p}\right),
\end{equation}
with $c$ defined in~\eqref{eqn:constant-c-definition}, provided its diagonalization
space contains every configuration retained by ASQCI
from the same raw samples.
Moreover, $E_p^{\mathrm{ASQD}}$ converges to $E_0$
almost surely.
\end{corollary}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Corollary_1_expectation` — the O(e^{-cp} + 1/p) bound for ASQD
`ASQCI.Corollary1Random.asqd_bigO_random`, proved at [`Common/ASQCI/Convergence/Corollary1Random.lean` line 43](../Common/ASQCI/Convergence/Corollary1Random.lean#L43)

```lean
@ASQCI.Corollary1Random.asqd_bigO_random : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  [inst_2 : Nontrivial Z] {P : ASQCI.Setting Z} {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
  (R : (p : ℕ) → ASQCI.Adapt.Run P pool Λ ψ0 p) {κ : ℝ},
  (∀ (p : ℕ), ASQCI.Adapt.Run.PoolCondition (R p) κ) →
    ∀ (Einit : ℝ),
      (∀ (p : ℕ), ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R p) 0) = Einit) →
        Einit < ASQCI.Setting.E1 P →
          ∀ (M : (p : ℕ) → ASQCI.Shots.ShotModel Z (Fin p)) (N : ℕ),
            1 ≤ N →
              ∀ (S0 : Finset Z),
                Finset.Nonempty S0 →
                  ∀ (F : ℕ → ℝ) (Fmin : ℝ),
                    0 < Fmin →
                      (∀ (j : ℕ), 1 ≤ j → Fmin ≤ F j) →
                        (∀ (p : ℕ) (i : Fin p) (z : Z),
                            F (↑i + 1) * ‖WithLp.ofLp ((ASQCI.Adapt.Run.C (R p) (↑i + 1)) ψ0) z‖ ^ 2 ≤
                              ASQCI.Shots.q (M p) i z) →
                          ∀ {Ωr : ℕ → Type} [inst_3 : (p : ℕ) → Fintype (Ωr p)]
                            (πr : (p : ℕ) → ASQCI.Advantage.Corollary2.FinProb (Ωr p))
                            (D : (p : ℕ) → (ASQCI.Shots.Omega Z fun x => N) → Ωr p → Finset Z),
                            (∀ (p : ℕ) (ω : ASQCI.Shots.Omega Z fun x => N) (ρ : Ωr p),
                                ASQCI.Shots.retained S0 ω ⊆ D p ω ρ) →
                              (fun p =>
                                  ∑ ω,
                                    ASQCI.Shots.weight (M p) (fun x => N) ω *
                                      ASQCI.Advantage.Corollary2.FinProb.E (πr p) fun ρ =>
                                        ASQCI.ES (ASQCI.Setting.H P) (D p ω ρ) - ASQCI.Setting.E0 P) =O[Filter.atTop]
                                fun p => Real.exp (-(κ * (ASQCI.Setting.E1 P - Einit) / (2 * Λ) * ↑p)) + 1 / ↑p
```

### `Paper.Corollary_1_almost_sure` — almost-sure convergence for ASQD
`ASQCI.Corollary1Random.asqd_almost_sure_random`, proved at [`Common/ASQCI/Convergence/Corollary1Random.lean` line 77](../Common/ASQCI/Convergence/Corollary1Random.lean#L77)

```lean
@ASQCI.Corollary1Random.asqd_almost_sure_random : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  [inst_2 : Nontrivial Z] {P : ASQCI.Setting Z} {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
  (R : (p : ℕ) → ASQCI.Adapt.Run P pool Λ ψ0 p) {κ : ℝ},
  (∀ (p : ℕ), ASQCI.Adapt.Run.PoolCondition (R p) κ) →
    ∀ (Einit : ℝ),
      (∀ (p : ℕ), ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R p) 0) = Einit) →
        Einit < ASQCI.Setting.E1 P →
          ∀ (M : ASQCI.Shots.ShotModel Z ℕ) (N : ℕ),
            1 ≤ N →
              ∀ (S0 : Finset Z),
                Finset.Nonempty S0 →
                  ∀ (F : ℕ → ℝ) (Fmin : ℝ),
                    0 < Fmin →
                      (∀ (j : ℕ), 1 ≤ j → Fmin ≤ F j) →
                        (∀ (p : ℕ) (i : Fin p) (z : Z),
                            F (↑i + 1) * ‖WithLp.ofLp ((ASQCI.Adapt.Run.C (R p) (↑i + 1)) ψ0) z‖ ^ 2 ≤
                              ASQCI.Shots.q M (↑i) z) →
                          ∀ {Ωr : ℕ → Type} (D : (p : ℕ) → (ℕ → Fin N → Option Z) → Ωr p → Finset Z),
                            (∀ (p : ℕ) (ω : ℕ → Fin N → Option Z) (ρ : Ωr p),
                                ASQCI.Shots.retained S0 (ASQCI.Theorem1Ae.restrictRun p ω) ⊆ D p ω ρ) →
                              ∀ᵐ (ω : ℕ → Fin N → Option Z) ∂ASQCI.Theorem1Ae.runMeasure M N,
                                ∀ (ρ : (p : ℕ) → Ωr p),
                                  Filter.Tendsto (fun p => ASQCI.ES (ASQCI.Setting.H P) (D p ω (ρ p))) Filter.atTop
                                    (nhds (ASQCI.Setting.E0 P))
```
