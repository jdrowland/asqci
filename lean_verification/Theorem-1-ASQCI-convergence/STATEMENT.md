# Theorem 1 (ASQCI convergence)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{thm:adapt-qsci-convergence}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: e3b711d75e95a5105c00c566a0501a1ab01e983e5febcbdb727d17fa141c6671`

```latex
\begin{theorem}[ASQCI convergence]
\label{thm:adapt-qsci-convergence}
The expected ASQCI energy error after $p$ iterations is
\begin{equation}
    \mathbb{E}[E_p - E_0]
    = O \left( e^{-cp}+\frac{1}{p} \right),
\end{equation}
for a fixed number $N \ge 1$ of raw shots per iteration and
fidelities bounded below independently of $p$,
$F_j \ge F_{\min} > 0$ for all $j \ge 1$,
and
\begin{equation} \label{eqn:constant-c-definition}
    c:=\frac{\kappa(E_1-E_{\mathrm{init}})}{2\Lambda}>0 
\end{equation}
with
\begin{equation} \label{eqn:initial-energy-assumption}
    E_{\mathrm{init}}
    := \langle\psi_0|\H|\psi_0\rangle < E_1.
\end{equation}
The energy estimate $E_p$ converges almost surely to $E_0$.
\end{theorem}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Theorem_1_expectation` — the O(e^{-cp} + 1/p) bound
`ASQCI.Theorem1.theorem1_bigO`, proved at [`Common/ASQCI/Convergence/Theorem1.lean` line 300](../Common/ASQCI/Convergence/Theorem1.lean#L300)

```lean
@ASQCI.Theorem1.theorem1_bigO : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z] [inst_2 : Nontrivial Z]
  {P : ASQCI.Setting Z} {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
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
                          (fun p =>
                              ASQCI.Shots.expect (M p) (fun x => N) fun ω =>
                                ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω) -
                                  ASQCI.Setting.E0 P) =O[Filter.atTop]
                            fun p => Real.exp (-(κ * (ASQCI.Setting.E1 P - Einit) / (2 * Λ) * ↑p)) + 1 / ↑p
```

### `Paper.Theorem_1_explicit_bound` — the explicit bound displayed after Theorem 1 in the paper: E[E_p - E_0] <= 4WL/(e N F_min p) + 4W(E_init - E_0) e^{-cp}/Delta for p >= 1, L = |supp g|
`ASQCI.Theorem1.expected_error_bound`, proved at [`Common/ASQCI/Convergence/Theorem1.lean` line 100](../Common/ASQCI/Convergence/Theorem1.lean#L100)

```lean
@ASQCI.Theorem1.expected_error_bound : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  [inst_2 : Nontrivial Z] {P : ASQCI.Setting Z} {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
  {p : ℕ} (R : ASQCI.Adapt.Run P pool Λ ψ0 p) {κ : ℝ},
  ASQCI.Adapt.Run.PoolCondition R κ →
    ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0) < ASQCI.Setting.E1 P →
      1 ≤ p →
        ∀ (M : ASQCI.Shots.ShotModel Z (Fin p)) (N : ℕ),
          1 ≤ N →
            ∀ (S0 : Finset Z),
              Finset.Nonempty S0 →
                ∀ (F : ℕ → ℝ) (Fmin : ℝ),
                  0 < Fmin →
                    (∀ (j : ℕ), 1 ≤ j → j ≤ p → Fmin ≤ F j) →
                      (∀ (i : Fin p) (z : Z),
                          F (↑i + 1) * ‖WithLp.ofLp ((ASQCI.Adapt.Run.C R (↑i + 1)) ψ0) z‖ ^ 2 ≤ ASQCI.Shots.q M i z) →
                        (ASQCI.Shots.expect M (fun x => N) fun ω =>
                            ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω) - ASQCI.Setting.E0 P) ≤
                          4 * ASQCI.Setting.width P * ↑(Finset.card {z | WithLp.ofLp (ASQCI.Setting.g P) z ≠ 0}) /
                              (Real.exp 1 * ↑N * Fmin * ↑p) +
                            4 * ASQCI.Setting.width P *
                                  (ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0) - ASQCI.Setting.E0 P) /
                                ASQCI.Setting.gap P *
                              Real.exp
                                (-(κ * (ASQCI.Setting.E1 P - ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0)) / (2 * Λ) *
                                    ↑p))
```

### `Paper.Theorem_1_almost_sure` — E_p -> E_0 almost surely
`ASQCI.Theorem1Ae.almost_sure_convergence`, proved at [`Common/ASQCI/Convergence/Theorem1AlmostSure.lean` line 141](../Common/ASQCI/Convergence/Theorem1AlmostSure.lean#L141)

```lean
@ASQCI.Theorem1Ae.almost_sure_convergence : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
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
                          ∀ᵐ (ω : ℕ → Fin N → Option Z) ∂ASQCI.Theorem1Ae.runMeasure M N,
                            Filter.Tendsto
                              (fun p =>
                                ASQCI.ES (ASQCI.Setting.H P)
                                  (ASQCI.Shots.retained S0 (ASQCI.Theorem1Ae.restrictRun p ω)))
                              Filter.atTop (nhds (ASQCI.Setting.E0 P))
```
