# Minimax risk for low-rank matrix certification under a diagonal response requirement

David LaPierre · December 2026 · v1.0.0 · 43 pages

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Checks](checks/README.md) · [Lean](lean/README.md) · [Release](https://github.com/Hatsuwr/diagonal-matrix-certification/releases/tag/v1.0.0) · [Series](https://github.com/Hatsuwr/approximation-and-recovery)

Part I reduces adaptive queries to a game on observation sets and answers. For a uniform diagonal, equal ranks and correct issuance at the reference, Theorem 10 determines exactly when the optimal risk is the required response rate times the smallest unread fraction of unordered pairs. Corollary 11 gives the cost in distinct pairs. Parts II and III study sampling and optimal responses. Proposition 19 connects the matrix problem to laws on the circle.

## Reproduce the checks

From the repository root, use Python 3.12 with the [dependencies listed here](checks/README.md).

    python -I -B -S verify.py
    python -B checks/run.py

The first command checks the file inventory. The second runs examples and arithmetic tests with assertions enabled. See the [recorded output](checks/results.txt) and [verification limits](VERIFICATION_STATUS.md).

## Lean verification

Lean verifies the sharp equality ranges and strict converse in Theorem 10, the cost in Corollary 11, mixed-budget lower bounds and the one-miss reduction, and the phase criterion in Corollary 18. The quantitative gain estimate and two-way transfer have written proofs. See the [statement guide](lean/README.md) and the [printed types and axiom reports](lean/statements.txt). To run the automated proof checks, follow the [rebuild instructions](VERIFICATION_STATUS.md#rebuild-the-proofs).

## Related papers

- [Orthogonal representations and colorable subgraphs of perfect graphs](https://github.com/Hatsuwr/orthogonal-graph-representations/releases/tag/v1.0.0)
- [Low-rank recovery with required coverage from column and entry queries](https://github.com/Hatsuwr/low-rank-query-coverage/releases/tag/v1.0.0)
- [Orbit records and transport under a lower bound on arc mass](https://github.com/Hatsuwr/orbit-records-and-transport/releases/tag/v1.0.0)

## Citation and credit

Cite the [versioned manuscript](https://github.com/Hatsuwr/diagonal-matrix-certification/releases/tag/v1.0.0) using [CITATION.cff](CITATION.cff). See [contributions and AI assistance](PROVENANCE.md) and [licensing](LICENSE_SCOPE.md). The paper is offered under CC BY 4.0. Original code is MIT licensed. Third-party rights are unchanged.
