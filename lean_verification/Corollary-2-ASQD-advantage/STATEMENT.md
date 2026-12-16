# Corollary 2 (ASQD advantage)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{thm:adapt-sqd-advantage}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: a54c5f25ff0052245142146412ede7fc9f7cdda024c31745f15d7ab1e7d50c52`

```latex
\begin{corollary}[ASQD advantage]
\label{thm:adapt-sqd-advantage}
ASQD yields a lower expected energy than SQD
applied to any individual circuit with the same total
number of raw shots,
\begin{equation}
    \mathbb{E}[E_p^{\mathrm{ASQD}}]
    < \min_{1\le j\le p}
      \mathbb{E}[E_j^{\mathrm{single,SQD}}],
\end{equation}
provided
\begin{equation}
    W M_{\mathrm{pool}}^{\mathrm{ASQD}}
    < \Delta\min_{1\le j\le p}M_j^{\mathrm{single,SQD}}.
\end{equation}
Here, $M_{\mathrm{pool}}^{\mathrm{ASQD}}$ and $M_j^{\mathrm{single,SQD}}$ are the expected ground state probabilities omitted from the pooled and single-circuit SQD diagonalization spaces, respectively, after configuration recovery.
\end{corollary}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Corollary_2` — minimum over all single circuits
`ASQCI.Advantage.Corollary2.corollary2_min`, proved at [`Common/ASQCI/Advantage/Corollary2.lean` line 78](../Common/ASQCI/Advantage/Corollary2.lean#L78)

```lean
@ASQCI.Advantage.Corollary2.corollary2_min : ∀ {Z : Type u_1} [inst : Fintype Z] [inst_1 : DecidableEq Z] {Ω : Type u_2}
  [inst_2 : Fintype Ω] {ι : Type u_3} [inst_3 : Fintype ι] [inst_4 : Nonempty ι] {Ωj : ι → Type u_4}
  [inst_5 : (j : ι) → Fintype (Ωj j)] (P : ASQCI.Setting Z) [inst_6 : Nontrivial Z]
  (πp : ASQCI.Advantage.Corollary2.FinProb Ω) (Sp : Ω → Finset Z),
  (∀ (ω : Ω), Finset.Nonempty (Sp ω)) →
    ∀ (πj : (j : ι) → ASQCI.Advantage.Corollary2.FinProb (Ωj j)) (Sj : (j : ι) → Ωj j → Finset Z),
      (∀ (j : ι) (ω : Ωj j), Finset.Nonempty (Sj j ω)) →
        (ASQCI.Setting.width P * ASQCI.Advantage.Corollary2.Momit P πp Sp <
            ASQCI.Setting.gap P * Finset.inf' Finset.univ ⋯ fun j => ASQCI.Advantage.Corollary2.Momit P (πj j) (Sj j)) →
          (ASQCI.Advantage.Corollary2.FinProb.E πp fun ω => ASQCI.ES (ASQCI.Setting.H P) (Sp ω)) <
            Finset.inf' Finset.univ ⋯ fun j =>
              ASQCI.Advantage.Corollary2.FinProb.E (πj j) fun ω => ASQCI.ES (ASQCI.Setting.H P) (Sj j ω)
```
