# Lemma 2 (energy bounds from omitted probability)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{lemma:energy-omitted-weight}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: ff35f4df5ad77c65e93dabdeff139950c85f60458a7e43417e7026feb912c049`

```latex
\begin{lemma}[Energy bounds from omitted probability]
\label{lemma:energy-omitted-weight}
Under the Hamiltonian assumptions of
Sec.~\ref{sec:algorithms}, let $\mathcal{S}$ be a
nonempty configuration set and let $E(\mathcal{S})$
be the lowest eigenvalue of $\H$ restricted to
$\operatorname{span}\mathcal{S}$. Then
\begin{equation}
\label{eqn:energy-omitted-weight-bounds}
    \Delta\sum_{|z\rangle\notin\mathcal{S}}\mu_z
    \le E(\mathcal{S})-E_0
    \le W\sum_{|z\rangle\notin\mathcal{S}}\mu_z,
\end{equation}
where $\mu_z:=|\langle z|g\rangle|^2$.
\end{lemma}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Lemma_2` — both bounds
`ASQCI.Setting.lemma2`, proved at [`Common/ASQCI/Spectral/EnergyOmittedWeight.lean` line 105](../Common/ASQCI/Spectral/EnergyOmittedWeight.lean#L105)

```lean
@ASQCI.Setting.lemma2 : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z] (P : ASQCI.Setting Z)
  [inst_2 : Nontrivial Z] {S : Finset Z},
  Finset.Nonempty S →
    ASQCI.Setting.gap P * ∑ z ∈ Sᶜ, ASQCI.Setting.mu P z ≤ ASQCI.ES (ASQCI.Setting.H P) S - ASQCI.Setting.E0 P ∧
      ASQCI.ES (ASQCI.Setting.H P) S - ASQCI.Setting.E0 P ≤ ASQCI.Setting.width P * ∑ z ∈ Sᶜ, ASQCI.Setting.mu P z
```
