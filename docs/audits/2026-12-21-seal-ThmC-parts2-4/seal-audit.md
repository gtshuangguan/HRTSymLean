# Seal audit: thmC_measure_zero, thmC_dimH_le_one_of_marstrand, thmC_totallyDisconnected (commit e47fa16)

## Verdict: PASS_WITH_NOTES (no defect found; notes are judgments, not failures)

## Findings
1. Frozen diffs 5c5c08c..e47fa16 for ThmCMeasureZero/ThmCDimH/ThmCTotallyDisconnected and the Defs Besicovitch/Marstrand: only `by sorry` -> `by exact HRTSym.Provider.<name> ...` inside FROZEN_ANCHOR_PROOF markers. Defs files unchanged. Guard prints FROZEN-ANCHOR GUARD OK (rc 0).
2. Besicovitch def: compact K ⊆ ℝ×ℝ (sup metric), t ≥ 0, μH[t] K = ⊤ ⇒ ∃ compact K' ⊆ K with 0 < μH[t] K' < ⊤. This is the true Besicovitch/Davies/Howroyd theorem (stated for compact sets, weaker than analytic sets). Sup metric is bi-Lipschitz to Euclidean, so μH[t] finiteness/positivity is preserved. Not stronger than the real theorem.
   Marstrand def: compact K, 1<t≤2, 0<μH[t]K<⊤ ⇒ ∃ line (p, v≠0) with dimH(K ∩ line) = t-1. Real theorem (Mattila 10.10 plus the slice bound ∫H^{t-1}(K∩L) ≲ H^t(K) < ∞): positive-measure set of lines with H^{t-1}(slice)>0 and a.e. slice with finite H^{t-1}, so exact dimension t-1 on some line; also true at t=2 (positive area ⇒ slices of dimension 1). Existence form is weaker than the full theorem. Not vacuous or too cheap. Both are hypotheses of the dimH anchor only; they are true statements, so no vacuity. Note: the dimH anchor is conditional on them; its use of t in (1, min(dimH,2)] is consistent with the t≤2 range (K⊆ℝ² has dimH ≤ 2).
3. Statement fidelity: statements equal Theorem C parts (measure zero, dimH ≤ 1, totally disconnected) for extensionFailureSet g Λ₃, g ≠ 0, card Λ₃ = 3. Paper proof (L1684-1764) is mirrored by measure_zero_of_C1 (vertical slices, Tonelli via prod_apply), dimH_le_one_of_C1 (t∈(1,min(dimH,2)), Besicovitch, Marstrand, finite slice has dimH 0), isTotallyDisconnected_of_C1_C2 (compact connected, projection, unique fibre r, strip, graph, chord contradiction).
4. LineCondC1 K: ∀ p v, v ≠ 0 → (K ∩ lineThrough p v).encard ≤ 3 = (C1). LineCondC2 K: ∀ p q v, v≠0, both lines meet K in ≥2 points ⇒ lineThrough p v = lineThrough q v = (C2) (at most one line per direction with ≥2 points). lineThrough p v = {p + s•v}; with v ≠ 0 it is a genuine line (membership lemmas s5_mem_line_oblique/vertical confirm both parametrisations). Directions are all of v ≠ 0.
5. Axioms: all three theorems plus eConstraints_of_thmA, thmA, thmC_isCompact depend only on propext, Classical.choice, Quot.sound.
6. Grep (sorry|axiom|native_decide|maxHeartbeats|admit|unsafe|implemented_by|extern|opaque) over EConstraints, LineSets, three Providers, three Frozen files: no hits except the 4 `set_option backward.isDefEq.respectTransparency false in` and `import all HRTSym.Infra.LineSets`. Repo-wide grep outside Frozen: only a docstring word "admitted" in Infra/DZ/Scales.lean; no sorry in Frozen/*.lean outside comments.
   - `backward.isDefEq.respectTransparency false` only relaxes elaborator defeq transparency (a compatibility option); it can make elaboration succeed more often but the kernel rechecks every term. No soundness effect.
   - `import all` merely exposes private/implementation decls of LineSets to EConstraints under the module system; no soundness effect.
7. leanchecker (lake env leanchecker HRTSym.Frozen.X): exit 0 for ThmCMeasureZero, ThmCDimH, ThmCTotallyDisconnected (replays whole import closure incl. ThmA, ThmCIsCompact).
8. eConstraints_of_thmA reductions: C1 (s5_lineCondC1) needs no Thm A: any 4 distinct points of E on a line are independent by s5_line_independent (vertical: translation+modulation independence; oblique v.1≠0: chirp by r=-v2/v1 then Fourier, reduces to vertical), contradict dim span ≤3 (s5_card_le_of_independent). C2 (s5_lineCondC2) splits by_cases v.1 = 0: vertical (φ=x, s5_mem_line_vertical, s5_vertical_four) and v.1 ≠ 0 oblique (φ=y+(-v2/v1)x, s5_mem_line_oblique, s5_oblique_four via chirp then Fourier mapping to vertical case). Every v ≠ 0 falls in exactly one case, so all directions covered. s5_vertical_four: translate, dilate by c=1/|b₂-b₁| so the two points on the first vertical line become (0,0),(0,k) with k=±1, applying hA with F={0,k}, a=(a₂-a₁)/c≠0, b's c(d_i-b₁) distinct. hA is exactly the frozen thmA shape (the call HRTSym.eConstraints_of_thmA HRTSym.thmA typechecks). Unimodular covariance constants checked via ‖c‖=1 hypotheses in s5_indep_transport.

## Notes (non-blocking)
- DimH anchor is conditional on hBes/hMar as Props; fidelity depends on those frozen defs being true (they are, as argued above).
- Provider proofs re-derive eConstraints_of_thmA twice (harmless).

## Commands (all rc 0)
- `git diff 5c5c08c e47fa16 -- <3 frozen + 2 Defs>`: only `sorry` -> provider call.
- `python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` -> FROZEN-ANCHOR GUARD OK
- `tools/lean-gate.sh check /tmp/audit-c24/ax.lean` -> '#print axioms' for the 6 names: [propext, Classical.choice, Quot.sound]
- `lake env leanchecker HRTSym.Frozen.{ThmCMeasureZero,ThmCDimH,ThmCTotallyDisconnected}` -> rc=0, no output
- grep as above.
