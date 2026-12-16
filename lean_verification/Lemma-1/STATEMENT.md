# Lemma 1

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{lemma:adapt-circuit-convergence}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: bc5995678afd5cf47a77b4fb6217e6c65fe80127db925c46b2895b98e2cc7623`

```latex
\begin{lemma}
\label{lemma:adapt-circuit-convergence}
Under the Hamiltonian, initialization, and operator-pool
assumptions in Sec.~\ref{sec:algorithms}, Algorithm~\ref{alg:adapt} guarantees
\begin{equation} \label{eqn:lemma1-energy-bound}
    0 \le E_j^{\mathrm{circ}} - E_0
    \le (E_{\mathrm{init}}-E_0)\gamma^j
\end{equation}
at every iteration $1 \le j \le p$, where
\begin{equation}
    \gamma:=
    1-\frac{\kappa(E_1-E_{\mathrm{init}})}{\Lambda}
    \in[0,1).
\end{equation}
\end{lemma}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Lemma_1` — circuit-energy contraction
`ASQCI.Adapt.Run.lemma1`, proved at [`Common/ASQCI/Adapt/Lemma1.lean` line 27](../Common/ASQCI/Adapt/Lemma1.lean#L27)

```lean
@ASQCI.Adapt.Run.lemma1 : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z] [inst_2 : Nontrivial Z]
  {P : ASQCI.Setting Z} {pool : Finset (ASQCI.Adapt.Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}
  (R : ASQCI.Adapt.Run P pool Λ ψ0 p) {κ : ℝ},
  ASQCI.Adapt.Run.PoolCondition R κ →
    ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0) < ASQCI.Setting.E1 P →
      (0 ≤ 1 - κ * (ASQCI.Setting.E1 P - ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0)) / Λ ∧
          1 - κ * (ASQCI.Setting.E1 P - ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0)) / Λ < 1) ∧
        ∀ j ≤ p,
          0 ≤ ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R j) - ASQCI.Setting.E0 P ∧
            ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R j) - ASQCI.Setting.E0 P ≤
              (ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0) - ASQCI.Setting.E0 P) *
                (1 - κ * (ASQCI.Setting.E1 P - ASQCI.Adapt.Ecirc P ψ0 (ASQCI.Adapt.Run.C R 0)) / Λ) ^ j
```
