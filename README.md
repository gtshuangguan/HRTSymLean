# HRTSymLean

Lean 4 verification of S. Guan and K. A. Okoudjou, *The HRT Conjecture for Symmetric
Configurations and Real-Valued Functions* (arXiv:2607.26878v2), following the
frozen-anchor workflow of Scott Armstrong's LeanAutoformalizationSkills.

Status (2026-12-21): all 20 frozen anchors are SEALED (9 definitions, 11 theorems), each theorem
depending only on `propext`, `Classical.choice`, `Quot.sound`, kernel-replayed by `leanchecker`,
and independently seal-audited. Proved: Theorem A, Theorem 3.1, Corollary B, the Λ_{α,β}
corollary, Theorem C parts 1, 2, 4, 5, Lemma 4.1 and Demeter–Zaharescu Proposition 2.1.
Theorem C part 3 (dim_H ≤ 1) is proved relative to Besicovitch's subset theorem and Marstrand's
slicing theorem, which its frozen statement takes as hypotheses. No Linnell, three-point HRT or
Okoudjou–Pfander input is used (routes R-1..R-7). See `docs/STATUS.md`. Pinned sources are in `source/`;
deviations and findings ledgers are in `docs/`.

Toolchain: Lean v4.37.1, Mathlib v4.37.1.
