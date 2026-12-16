# Theorem 2 (ASQCI advantage)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{thm:adapt-qsci-advantage}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: b727c984c8dace4b224d52f26300b01c64c38a96d89e6801fa10f7e5dedd62f4`

```latex
\begin{theorem}[ASQCI advantage]
\label{thm:adapt-qsci-advantage}
ASQCI  yields a lower expected energy than QSCI
applied to any individual circuit with the same
total number of shots,
\begin{equation}
    \mathbb{E}[E_p^{\mathrm{ASQCI}}] < \min_{1\le j\le p} \mathbb{E}[E_j^{\mathrm{single, QSCI}}] ,
\end{equation}
provided that 
\begin{equation}
\label{eqn:adapt-qsci-advantage-condition}
    W M_{\mathrm{pool}}^{\mathrm{ASQCI}} < \Delta\min_{1\le j\le p}M_j^{\mathrm{single, QSCI}}.
\end{equation}
\end{theorem}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Theorem_2` — minimum over all single circuits
`ASQCI.Advantage.theorem2_min`, proved at [`Common/ASQCI/Advantage/Theorem2.lean` line 100](../Common/ASQCI/Advantage/Theorem2.lean#L100)

```lean
@ASQCI.Advantage.theorem2_min : ∀ {Z : Type u_1} {ι : Type u_2} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  [inst_2 : Fintype ι] [inst_3 : DecidableEq ι] (P : ASQCI.Setting Z) [inst_4 : Nontrivial Z] [inst_5 : Nonempty ι]
  (M : ASQCI.Shots.ShotModel Z ι) (N : ι → ℕ) {S0 : Finset Z},
  Finset.Nonempty S0 →
    (ASQCI.Setting.width P * ASQCI.Shots.Mpool M N S0 (ASQCI.Setting.mu P) <
        ASQCI.Setting.gap P *
          Finset.inf' Finset.univ ⋯ fun j => ∑ z ∈ S0ᶜ, ASQCI.Setting.mu P z * (1 - ASQCI.Shots.q M j z) ^ ∑ i, N i) →
      (ASQCI.Shots.expect M N fun ω => ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)) <
        Finset.inf' Finset.univ ⋯ fun j =>
          ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M j) (fun x => ∑ i, N i) fun ω =>
            ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)
```

### `Paper.Theorem_2_per_circuit` — one single circuit j
`ASQCI.Advantage.theorem2`, proved at [`Common/ASQCI/Advantage/Theorem2.lean` line 86](../Common/ASQCI/Advantage/Theorem2.lean#L86)

```lean
@ASQCI.Advantage.theorem2 : ∀ {Z : Type u_1} {ι : Type u_2} [inst : Fintype Z] [inst_1 : DecidableEq Z]
  [inst_2 : Fintype ι] [inst_3 : DecidableEq ι] (P : ASQCI.Setting Z) [inst_4 : Nontrivial Z]
  (M : ASQCI.Shots.ShotModel Z ι) (N : ι → ℕ) {S0 : Finset Z},
  Finset.Nonempty S0 →
    (∀ (j : ι),
        ASQCI.Setting.width P * ASQCI.Shots.Mpool M N S0 (ASQCI.Setting.mu P) <
          ASQCI.Setting.gap P * ∑ z ∈ S0ᶜ, ASQCI.Setting.mu P z * (1 - ASQCI.Shots.q M j z) ^ ∑ i, N i) →
      ∀ (j : ι),
        (ASQCI.Shots.expect M N fun ω => ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)) <
          ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M j) (fun x => ∑ i, N i) fun ω =>
            ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained S0 ω)
```
