# Seal audit: HRTSym.thmC_isCompact (d2ab569)
## Verdict: PASS_WITH_NOTES
## Findings
1. (info) Frozen diff 5c5c08c..d2ab569 changes one line: `by sorry` -> `by exact HRTSym.Provider.thmC_isCompact g hg Λ₃ hΛ`, between the proof markers. check_frozen_anchors.py prints "FROZEN-ANCHOR GUARD OK".
2. (info) Statement fidelity OK. extensionFailureSet = {l | tfShift l g ∈ span (tfShift z g, z∈Λ₃)}, with tfShift = M_b T_a, matching the paper's 𝓔 (L338-347, Def 5.1). L2R = Lp ℂ 2 volume. `#check` shows frozen and provider theorems have identical types (g, hg, Λ₃, hΛ : card = 3 -> IsCompact).
3. (info) `#print axioms HRTSym.thmC_isCompact` = [propext, Classical.choice, Quot.sound]. Grep of Provider and StftDecayR for sorry/axiom/native_decide/maxHeartbeats/admit/unsafe/implemented_by/extern/csimp/opaque/set_option: none. No redefinition of extensionFailureSet, tfShift or L2R. The only hit is `local instance : Fact ((2:ℝ≥0∞) ≠ ∞)` in StftDecayR, a harmless true fact, scoped locally.
4. (info) `lake env leanchecker HRTSym.Frozen.ThmCIsCompact` exit 0 (no --fresh).
5. (note, minor) Route R-3 conformance OK. Closed: s3_continuous_tfShift_apply (strong continuity, proved in the file) + V.isClosed_of_finiteDimensional preimage. Bounded: s3_tendsto_stft_cocompact is stated honestly: `Tendsto (s3_stft g f) (cocompact (ℝ×ℝ)) (𝓝 0)`, with s3_stft g f z = ⟪π(z)g, f⟫ (not a degenerate filter). It is proved by the π(w)-shift trick with σ(z,w)=1/2, W z -> 0, so it needs no Okoudjou-Pfander citation. The provider takes an orthonormal basis b of V and sets F z = Σ|⟪π(z)g,b_i⟫|² -> 0 on cocompact. For z∈𝓔, F z = ‖g‖² > 0 (Parseval in V + isometry), so 𝓔 lies in a compact K, closed subset of compact. Nothing cites an external result. Note: hΛ (card = 3) is unused (linter warning), since compactness holds for any finite Λ₃. That is harmless, the statement is still the paper's, and the warning is only a linter warning.
6. (info) Import hygiene OK. Provider imports only Mathlib, Frozen.Defs.ExtensionFailureSet and Infra.StftDecayR. StftDecayR imports Frozen.Defs.TfShift and Infra.EBasic (which imports Defs.L2R, Defs.E). All of these are SEALED defs. The 10 DRAFT_SORRY anchors (ThmA, Thm31, CorB, CorCounterexampleConfig, ThmCMeasureZero, ThmCDimH, ThmCTotallyDisconnected, ThmCAeLinearIndependent, DZProp21, Lemma41) are not imported. The only files referencing Provider.ThmCIsCompact or StftDecayR are the provider and the frozen file.
## Commands run
- git diff 5c5c08c d2ab569 -- HRTSym/Frozen/ThmCIsCompact.lean (one-line diff above)
- python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json -> FROZEN-ANCHOR GUARD OK
- tools/lean-gate.sh build HRTSym.Frozen.ThmCIsCompact -> success (only the unused hΛ linter warning)
- tools/lean-gate.sh check /tmp/audit-c1/ax.lean -> axioms as above
- lake env leanchecker HRTSym.Frozen.ThmCIsCompact -> rc=0
- grep patterns as in item 3, and the manifest-state check via python in item 6
