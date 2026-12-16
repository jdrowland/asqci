# Proposition 3 (advantage under noise)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{prop:pooling-advantage-noise}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: 6967daaeeae98c8d194598b5dcf72a761aa726499c89be7fed89b4e24507d341`

```latex
\begin{proposition}[Advantage under noise]
\label{prop:pooling-advantage-noise}
    Under the assumptions of Sec.~\ref{sec:algorithms}, for the global depolarizing channel~\eqref{eqn:depolarizing} with $0 < f < 1$, there exist $p_\star$ and $N^\star$ such that ASQCI yields a lower expected energy than QSCI applied to the final circuit $C_p$ with the same total number of shots,
    \begin{equation}
    \label{eqn:noise-energy-advantage}
        \mathbb{E}[E_p^{\mathrm{ASQCI}}] < \mathbb{E}[E_p^{\mathrm{single, QSCI}}],
    \end{equation}
    for every iteration $p$ and per-iteration shot count $N$ satisfying
    \begin{equation} \label{eqn:depolarizing-depth-condition}
        p \ge \max\{p_\star, p_1\}
    \end{equation}
    and
    \begin{equation} \label{eqn:depolarizing-shot-condition}
        N^\star \le N \le \frac{(1 - f)(2^n - 1)\ln 2}{f}.
    \end{equation}
\end{proposition}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Proposition_3` — global depolarizing channel: there exist p_⋆ and N^⋆
`ASQCI.DepolarizingProp.prop3_exists`, proved at [`Common/ASQCI/Noise/Proposition3Exists.lean` line 43](../Common/ASQCI/Noise/Proposition3Exists.lean#L43)

```lean
@ASQCI.DepolarizingProp.prop3_exists : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  (P : ASQCI.Setting Z) [inst_2 : Nontrivial Z] {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
  (R : (p : ℕ) → ASQCI.Adapt.Run P pool Λ ψ0 p),
  ASQCI.DepolarizingProp.Trajectory P R →
    ∀ {κ : ℝ},
      (∀ (p : ℕ), ASQCI.Adapt.Run.PoolCondition (R p) κ) →
        ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R 0) 0) < ASQCI.Setting.E1 P →
          ∀ {S0 : Finset Z},
            Finset.Nonempty S0 →
              ∑ z ∈ S0, ASQCI.Setting.mu P z < 1 →
                ∀ {f : ℝ},
                  0 < f →
                    f < 1 →
                      ∀ {n : ℕ},
                        1 ≤ n →
                          ∃ pstar Ns,
                            1 ≤ pstar ∧
                              ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R pstar) pstar) - ASQCI.Setting.E0 P <
                                  ASQCI.Setting.gap P ^ 2 * (1 - ∑ z ∈ S0, ASQCI.Setting.mu P z) /
                                    (8 * ASQCI.Setting.width P) ∧
                                Ns =
                                    ASQCI.DepolarizingProp.Nstar P
                                      (ASQCI.DepolarizingProp.betaStar f pstar S0
                                        ((ASQCI.Adapt.Run.C (R pstar) pstar) ψ0)) ∧
                                  ∀ (p N : ℕ),
                                    pstar ≤ p →
                                      ∀ (hpos : 1 ≤ p),
                                        ASQCI.DepolarizingProp.p1 f N ≤ p →
                                          Ns ≤ N →
                                            ↑N ≤ (1 - f) * (2 ^ n - 1) * Real.log 2 / f →
                                              ∀ (M : ASQCI.Shots.ShotModel Z ↥(Finset.Icc 1 p)),
                                                (∀ (j : ↥(Finset.Icc 1 p)) (z : Z),
                                                    ASQCI.Shots.q M j z =
                                                      f ^ ↑j * ‖WithLp.ofLp ((ASQCI.Adapt.Run.C (R p) ↑j) ψ0) z‖ ^ 2 +
                                                        (1 - f ^ ↑j) * (1 / 2 ^ n)) →
                                                  (ASQCI.Shots.expect M (fun x => N) fun ω =>
                                                      ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)) <
                                                    ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M ⟨p, ⋯⟩)
                                                      (fun x => p * N) fun ω =>
                                                      ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)
```

### `Paper.Proposition_3_modified_channel` — modified channel ρ ↦ f^p ρ (no upper bound on N), stated in the text after the proposition
`ASQCI.DepolarizingProp.prop3_modified_exists`, proved at [`Common/ASQCI/Noise/Proposition3Exists.lean` line 69](../Common/ASQCI/Noise/Proposition3Exists.lean#L69)

```lean
@ASQCI.DepolarizingProp.prop3_modified_exists : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  (P : ASQCI.Setting Z) [inst_2 : Nontrivial Z] {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
  (R : (p : ℕ) → ASQCI.Adapt.Run P pool Λ ψ0 p),
  ASQCI.DepolarizingProp.Trajectory P R →
    ∀ {κ : ℝ},
      (∀ (p : ℕ), ASQCI.Adapt.Run.PoolCondition (R p) κ) →
        ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R 0) 0) < ASQCI.Setting.E1 P →
          ∀ {S0 : Finset Z},
            Finset.Nonempty S0 →
              ∑ z ∈ S0, ASQCI.Setting.mu P z < 1 →
                ∀ {f : ℝ},
                  0 < f →
                    f < 1 →
                      ∃ pstar Ns,
                        1 ≤ pstar ∧
                          ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C (R pstar) pstar) - ASQCI.Setting.E0 P <
                              ASQCI.Setting.gap P ^ 2 * (1 - ∑ z ∈ S0, ASQCI.Setting.mu P z) /
                                (8 * ASQCI.Setting.width P) ∧
                            Ns =
                                ASQCI.DepolarizingProp.Nstar P
                                  (ASQCI.DepolarizingProp.betaStar f pstar S0
                                    ((ASQCI.Adapt.Run.C (R pstar) pstar) ψ0)) ∧
                              ∀ (p N : ℕ),
                                pstar ≤ p →
                                  ∀ (hpos : 1 ≤ p),
                                    ASQCI.DepolarizingProp.p1 f N ≤ p →
                                      Ns ≤ N →
                                        ∀ (M : ASQCI.Shots.ShotModel Z ↥(Finset.Icc 1 p)),
                                          (∀ (j : ↥(Finset.Icc 1 p)) (z : Z),
                                              ASQCI.Shots.q M j z =
                                                f ^ ↑j * ‖WithLp.ofLp ((ASQCI.Adapt.Run.C (R p) ↑j) ψ0) z‖ ^ 2) →
                                            (ASQCI.Shots.expect M (fun x => N) fun ω =>
                                                ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)) <
                                              ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M ⟨p, ⋯⟩)
                                                (fun x => p * N) fun ω =>
                                                ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)
```
