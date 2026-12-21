# Seal audit: HRTSym.thmC_ae_linearIndependent (e47fa16)
**Verdict: PASS** (note: hC2 unused; see below)

## Findings
1. Diff 5c5c08c..e47fa16 on the Frozen file: single hunk, `by sorry` -> `by exact HRTSym.Provider.thmC_ae_linearIndependent g hg` inside the PROOF markers (the import of the Provider sits in the existing prefix). Frozen guard prints `FROZEN-ANCHOR GUARD OK`, rc=0.
2. Statement fidelity: `#synth MeasureSpace (Fin 4 → ℝ × ℝ)` gives `MeasureSpace.pi`; `rfl` checks pass for volume = Measure.pi (fun _ => volume) and volume on ℝ×ℝ = volume.prod volume. So volume is the product Lebesgue measure on (ℝ²)^4. `LinearIndependent ℂ (fun i => tfShift (μ i) g)` is the independence of the 4-tuple (injective when independent). Coinciding points give dependence, a null set, matching the source (L1766-1790 repeated-triple null set). tfShift z = modulation z.2 ∘ translation z.1 (π(x,ω)), as in the source.
3. `#print axioms` for the theorem and for linearIndependent_tfShift_vertical: [propext, Classical.choice, Quot.sound] only. grep for sorry|axiom|native_decide|maxHeartbeats|admit|unsafe|implemented_by|extern|opaque|set_option over AeIndep.lean, ExpPoly.lean and the Provider file: no matches.
4. `lake env leanchecker HRTSym.Frozen.ThmCAeLinearIndependent`: exit 0.
5. Mathematics, read line by line:
   - w8_measurableSet_dependenceSet: the dependence set equals det Gram = 0 (Matrix.det_gram_ne_zero_iff_linearIndependent), a preimage of {0} under a continuous map, so it is closed and measurable.
   - w8_measure_zero_pi_of_sections: uses piFinSuccAbove 0, which is measure preserving to volume.prod volume (volume_pi). The proof applies Measure.prod_apply_symm (integrating over the tail y of the x-section) and lintegral_eq_zero_iff'. It requires a.e. y with a null x-section. This is Tonelli and is correct. The section identification h_eq is proven.
   - w8Slice g y = {x | tfShift x g ∈ span(tail)}; closed (finite-dimensional submodule is closed, tfShift continuous).
   - w8_slice_vertical_finite: if a vertical section {b | (a,b) in slice} were infinite, take n+1 points. By linearIndependent_tfShift_vertical, these shifts are independent (for g ≠ 0, any finite set of b on a fixed vertical line). They lie in W = span of n vectors, so finrank ≤ n < n+1, a contradiction. Correct: at most n points per vertical line.
   - w8_slice_null: closed set with countable vertical sections is null by Measure.measure_prod_null_of_ae_null (a.e. a, countable b-section is null). Correct.
   - w8_ae_step: for a.e. y independent, x in dependence section implies (linearIndependent_finCons) tfShift x g in span(tail), so the section is within the slice (null). Fin.cons identification proved by simp. Induction from n=0 (empty family independent) to 3 steps. Correct.
6. hC2 (thmC_measure_zero hypothesis) is syntactically unused in the proof body of thmC_ae_linearIndependent_of_measure_zero; the provider still supplies it as an argument (thmC_measure_zero, which itself is covered by the axioms print). Plausible mathematically: the recursion needs only vertical-line independence, which holds for every length, so a.e. independence of every length n follows (consistent with Fubini; the source proof does the same but uses 3-point extension null sets). Note, not a defect: the proof is stronger than the source route and does not use Λ₃ extension failure sets at all; the dependence on thmC_measure_zero is only vacuous plumbing (an unused-variable lint could be cleaned up).

## Commands
- git diff 5c5c08c e47fa16 -- HRTSym/Frozen/ThmCAeLinearIndependent.lean -> one-line proof-body change
- python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json -> FROZEN-ANCHOR GUARD OK (rc 0)
- tools/lean-gate.sh check /tmp/audit-c5/ax.lean -> axioms [propext, Classical.choice, Quot.sound]; MeasureSpace.pi; rfl examples compile
- lake env leanchecker HRTSym.Frozen.ThmCAeLinearIndependent -> rc 0
- grep forbidden tokens -> none (grep rc 1)
