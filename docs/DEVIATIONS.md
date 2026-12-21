# Deviations ledger

Deliberate differences from the pinned source `source/arxiv-2607.26878v2-Revision.tex`
(sha256 01e7bf1b…64f2). Proof-route changes need an author ruling (SG) before work depends on them.

| ID | Location | Kind | Description | Status |
|---|---|---|---|---|
| S-1 | whole paper | scope | Targets: Thm A (L234), Thm 3.1 (L847), Cor B (L289), Thm C split into C.1-C.5 (L338), bonus Λ_{α,β} corollary (L307-L325). Out: intro direction remark (L246-L252), DZ Cor 2.3 (L553), "V has dimension three" (L333), extension-function remark (L1615). | RULED 2026-12-21 (SG) |
| S-2 | L338-L347 | split | Theorem C split into five anchors (compact, null, dim_H ≤ 1, totally disconnected, a.e. independence). | RULED 2026-12-21 (SG) |
| S-3 | L1735-L1747 | relative | Theorem C.3 (dim_H ≤ 1) proved relative to Besicovitch's subset theorem and Marstrand's slicing theorem, frozen as Props; not formalized. | RULED 2026-12-21 (SG) |
| S-4 | L501-L505 | scope | DZ Proposition 2.1 is formalized from source/demeter-zaharescu-2012-jmaa.pdf, not assumed. | RULED 2026-12-21 (SG) |
| D-1 | carriers | carrier | Native L²(ℝ) (`Lp ℂ 2 (volume : Measure ℝ)`), points in ℝ × ℝ, π(a,b) = M_b T_a. | RULED 2026-12-21 (SG) |
| R-1 | L842-L1204 | route | Theorem 3.1 derived from Theorem A with F = {-1,0,1}, b₁ = b, b₂ = -b, instead of §3 plus Okoudjou 2019 Thm 6. | RULED 2026-12-21 (SG, route card; docs/approvals/2026-12-21-routes.md) |
| R-2 | L1370-L1410, L979 | route | Linnell-free case split on (a ∈ ℚ?, ab ∈ ℚ?); single-term Q handled as constant |Q|. | RULED 2026-12-21 (SG, route card) |
| R-3 | L1640-L1642 | route | Boundedness of 𝓔 from STFT vanishing at infinity instead of Okoudjou 2019 Cor 2. | RULED 2026-12-21 (SG, route card) |
| R-4 | L1664-L1670 | route | (C2) from Theorem A (F = {0,1}) plus normalization by chirp, dilation and L² Fourier; (C1) from collinear HRT proved the same way. | RULED 2026-12-21 (SG, route card) |
| R-5 | L1786-L1810 | route | a.e. independence by Tonelli recursion using only vertical-line independence, not three-point HRT. | RULED 2026-12-21 (SG, route card) |
| R-6 | L1183-L1202 | route | Corollary B degenerate cases via Theorem 3.1 and s-periodicity of |g|. | RULED 2026-12-21 (SG, route card) |
| R-7 | L998-L1006 | route | Mean ergodic step replaced by the cheapest Mathlib route (von Neumann mean ergodic theorem is in Mathlib). | RULED 2026-12-21 (SG, route card) |
| D-2 | L307-L325 | statement | Λ_{α,β} corollary assumes α ≠ 0, β ≠ 0 (needed for Cor B after dilation; not printed). | RULED 2026-12-21 (SG, freeze card) |
| D-3 | L1730-L1747 | carrier | Besicovitch and Marstrand Props stated on ℝ × ℝ with the sup metric (bi-Lipschitz to Euclidean). | RULED 2026-12-21 (SG, freeze card) |
| D-4 | L484, DZ (3) | statement | Condition (3) with j from 1 (as in the paper), quantified over all E, D; Lemma 4.1 quantified over all E, D satisfying (3). | RULED 2026-12-21 (SG, freeze card) |
