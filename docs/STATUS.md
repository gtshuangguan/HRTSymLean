# Status of frozen anchors (2026-12-21)

All 11 theorem anchors and 9 definition anchors are SEALED. Every theorem depends only on
propext, Classical.choice, Quot.sound; `lake env leanchecker` exits 0 for every theorem module.
C.3 is conditional, by its frozen statement, on Besicovitch's subset theorem and Marstrand's slicing theorem (ruling S-3).

| Anchor | Paper item | Route | State |
|---|---|---|---|
| HRTSym.thmA | Theorem A | R-2 (no Linnell), R-7 | PROVED (sealed, independent seal audit PASS: docs/audits/2026-12-21-seal-thmA) |
| HRTSym.thm31 | Theorem 3.1 | R-1 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-reductions-31-B-counterexample) |
| HRTSym.corB | Corollary B | R-6 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-reductions-31-B-counterexample) |
| HRTSym.corCounterexampleConfig | Λ_{α,β} corollary | via Cor B | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-reductions-31-B-counterexample) |
| HRTSym.thmC_isCompact | Theorem C.1 | R-3 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-ThmCIsCompact) |
| HRTSym.thmC_measure_zero | Theorem C.2 | R-4 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-ThmC-parts2-4) |
| HRTSym.thmC_dimH_le_one_of_marstrand | Theorem C.3 (conditional) | R-4 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-ThmC-parts2-4) |
| HRTSym.thmC_totallyDisconnected | Theorem C.4 | R-4 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-ThmC-parts2-4) |
| HRTSym.thmC_ae_linearIndependent | Theorem C.5 (proof needs only vertical-line independence) | R-5 | PROVED (sealed, independent seal audit PASS: docs/audits/2026-12-21-seal-ThmC-part5) |
| HRTSym.dz_prop21 | DZ Proposition 2.1 | printed-proof gaps repaired | PROVED (sealed, independent seal audit PASS: docs/audits/2026-12-21-seal-DZProp21) |
| HRTSym.lemma41 | Lemma 4.1 | via dz_prop21 | PROVED (sealed, independent seal audit PASS_WITH_NOTES: docs/audits/2026-12-21-seal-Lemma41) |
