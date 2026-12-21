# Dead-code sweep

## Method
- /tmp/sweep/Sweep.lean loads every HRTSym module with theorem bodies and walks the constant closure (types and values) of (a) all 31 manifest exports and (b) those plus every graph LEAN_REF name and the w6 counterexample.
- Source declarations are matched to constants by declaration ranges; generated constants (_proof_, _simp_) are folded into their parent. A declaration is deleted only if nothing from it is in closure (b). Scripts: analyze.py, delete.py, list.py.
- Originals of HRTSym are in /tmp/sweep/orig/.

## Counts
- Source declarations in Infra/Provider: 515 -> 455 (60 deleted)
- Infra/Provider modules: 68 -> 66
- Infra/Provider lines (wc): 12611 -> 11542
- All HRTSym modules: 88 -> 86; lines 13343 -> 12274

Modules removed: HRTSym/Infra/DZ/ResiduePair.lean, HRTSym/Infra/DZ/Scales.lean (nothing imported them; HRTSym.lean unchanged).
Also edited: the ExpPoly module docstring (dropped the two-point/vertical-line claims).

## Deleted declarations
### HRTSym/Infra/ContFrac.lean (17)
- HRTSym.w3_dens_monotone
- HRTSym.w3_convergent_add_int
- HRTSym.w3_shift_invariant
- HRTSym.w3_convergent_den_add_int
- HRTSym.w3_partialQuotient
- HRTSym.w3_dens_recurrence
- HRTSym.w3_dens_strict_mono_from_one
- HRTSym.w3_N_recurrence
- HRTSym.w3_N_strict_mono_from_one
- HRTSym.w3_convergent_pos_of_one_lt
- HRTSym.w3_convergent_succ_of_unit_interval
- HRTSym.w3_den_one_sub
- HRTSym.w3_reflection_convergent_large
- HRTSym.w3_reflection_den_large
- HRTSym.w3_reflection_convergent_one
- HRTSym.w3_reflection_den_one
- HRTSym.w3_reflection_denominator_cases
### HRTSym/Infra/Covariance.lean (3)
- HRTSym.reflectionLI_surjective
- HRTSym.reflection
- HRTSym.reflection_tfShift
### HRTSym/Infra/DZ/Analytic.lean (1)
- HRTSym.dz_phase_taylor
### HRTSym/Infra/DZ/Continuants.lean (1)
- HRTSym.dz_den_two_step
### HRTSym/Infra/DZ/Convergent.lean (3)
- HRTSym.dz_tail_convergent_pos
- HRTSym.dz_convergent_den_succ
- HRTSym.dz_convergent_root_product
### HRTSym/Infra/DZ/Geometric.lean (4)
- HRTSym.dz_block_error_sum
- HRTSym.dz_main_block_sum
- HRTSym.dz_block_replacement_sum
- HRTSym.dz_den_inv_sqrt_sum
### HRTSym/Infra/DZ/NearFactors.lean (2)
- HRTSym.dz_natural_window_card
- HRTSym.dz_near_grid_product
### HRTSym/Infra/DZ/PhaseApprox.lean (1)
- HRTSym.dz_convergent_ineq6
### HRTSym/Infra/DZ/ReciprocalShift.lean (1)
- HRTSym.dz_reciprocal_shift_sum
### HRTSym/Infra/DZ/ResiduePair.lean (4)
- HRTSym.dz_reciprocal_pair
- HRTSym.dz_paired_blocks
- HRTSym.dz_opposite_residue_blocks
- HRTSym.dz_paired_blocks_boundary
### HRTSym/Infra/DZ/Scales.lean (4)
- HRTSym.dz_scale_crossing
- HRTSym.dz_scale_crossing_le
- HRTSym.dz_choose_l0
- HRTSym.dz_choose_l1
### HRTSym/Infra/DZ/WeightedAnnulus.lean (2)
- HRTSym.dz_weighted_annulus_sqrt
- HRTSym.dz_rational_blocks_sum
### HRTSym/Infra/ExpPoly.lean (7)
- HRTSym.expPoly_eq_zero_of_ae_zero
- HRTSym.w2_translation_zero
- HRTSym.w2_modulation_zero
- HRTSym.w2_pair_vertical_independent
- HRTSym.w2_translation_pair_independent
- HRTSym.w2_pair_same_modulation_independent
- HRTSym.two_point_independent
### HRTSym/Infra/FourierCov.lean (1)
- HRTSym.w4_fourier_toLp_memLp
### HRTSym/Infra/StftDecayR.lean (1)
- HRTSym.s3_norm_stft_le
### HRTSym/Infra/TfShiftBasic.lean (6)
- HRTSym.norm_tfShift
- HRTSym.tfShift_ne_zero
- HRTSym.translation_comp
- HRTSym.modulation_comp
- HRTSym.modulation_translation_comm
- HRTSym.tfShift_mem_span_translate
### HRTSym/Infra/ThmANormalize.lean (2)
- HRTSym.w11_modulation_tfShift
- HRTSym.w11_finset_subtype_sum

## Kept: graph reference (not reached from any export)
- dz_ineq9 (DZ/Analytic)
- dz_bounded_product (DZ/Elementary; no LEAN_REF of its own, needed by a referenced declaration)
- dz_small_N (DZ/Elementary)
- dz_ineq6 (DZ/Elementary)
- dz_small_j_harmonic (DZ/Harmonic; this module is not imported by HRTSym.lean, built via the lakefile glob)
- w6_nonzero_l2_can_vanish_on_unit_interval (Selection; counterexample, kept as instructed)

## Notes (graph not edited)
- graph/DEPGRAPH.md:292 has LEAN_REF HRTSym.par_den_fract, which does not exist (it did not exist before the sweep either). The depgraph check does not flag it.
- graph/DEPGRAPH.md:4361 and 4473 have LEAN_NOTEs saying dz_choose_l0 / dz_choose_l1 are unused; those are now deleted.

## Checks
$ tools/lean-gate.sh build -> Build completed successfully (18621 jobs), exit 0, no sorry warnings (linter warnings only; full log build.log)

```
$ python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json
FROZEN-ANCHOR GUARD OK
exit=0
$ python3 scripts/check_duplicate_names.py --root .
check_duplicate_names: PASSED (88 files)
exit=0
$ python3 scripts/check_lean_modules.py --root .
check_lean_modules: PASS (90 Lean files, 0 comparator configurations)
exit=0
$ python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --manifest graph/DEPGRAPH_COVERAGE.md --source-root . --require-complete-coverage --require-all-reachable --check
exit=0
$ lake env lean --run scripts/TrustBase.lean /tmp/sweep/trust-modules.txt HRTSym.Provider.corB HRTSym.Provider.corCounterexampleConfig HRTSym.Provider.dz_prop21 HRTSym.Provider.lemma41 HRTSym.Provider.thm31 HRTSym.Provider.thmA HRTSym.Provider.thmC_ae_linearIndependent HRTSym.Provider.thmC_dimH_le_one_of_marstrand HRTSym.Provider.thmC_isCompact HRTSym.Provider.thmC_measure_zero HRTSym.Provider.thmC_totallyDisconnected
roots: 11; constants reached: 66593; supplying modules outside core and Mathlib: 80 (written to /tmp/sweep/trust-modules.txt)
axioms reached: [Quot.sound, Classical.choice, propext]
TRUST-BASE WALK OK
exit=0
```
(the depgraph --check prints nothing on success)
