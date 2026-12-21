# Dedupe report

## Removed declarations -> replacement

| Removed | Was in | Replacement |
|---|---|---|
| s3_tfShift_apply_ae, s3_modulation_apply_ae | StftDecayR | tfShift_apply_ae, modulation_apply_ae (TfShiftBasic) |
| s3_continuous_tfShift_apply, s3_continuous_translation_apply, s3_continuous_modulation_apply | StftDecayR | continuous_*_apply (TfShiftBasic); ThmCIsCompact updated |
| s3_tfShift_zero_apply | StftDecayR | tfShift_zero |
| s3_continuous_character_left, s3_translation_eq_vadd, s3_tfShift_apply, local Fact instance | StftDecayR | deleted (only served removed proofs) |
| s5_charHom, s5_charHom_injective, s5_characters_independent, s5_analytic_expSum, s5_expSum_ae_ne_zero, s5_modulations_independent, s5_vertical_independent | EConstraints | new ExpPoly.linearIndependent_tfShift_vertical_of_injective (corollary of linearIndependent_tfShift_vertical) |
| s5_transport | EConstraints | w4_transport_linearIndependent (Covariance) |
| s5_e_ne_zero | EConstraints | not needed (norm_e) |
| thmC_ae_linearIndependent_of_measure_zero (unused hC2) | AeIndep | thmC_ae_linearIndependent_of_vertical |
| w4_e_add, ta1_e_add, l41_e_add | Covariance, ThmAIrr, Lemma41 | w1_e_add |
| w4_translation_apply_ae, w4_modulation_apply_ae, w4_tfShift_apply_ae | Covariance | translation/modulation/tfShift_apply_ae |
| w2_translation_apply_ae, w2_tfShift_apply_ae | ExpPoly | translation_apply_ae, tfShift_apply_ae |
| w7_star_e, ta1_conj_e, par_e_neg | Reductions, ThmAIrr, DZAll | new TfShiftBasic.star_e |
| ta2_e_ne_zero, ta1_ne_zero_e | ThmARat, ThmAIrr | new TfShiftBasic.e_ne_zero |
| dz_norm_e | DZ/Elementary | norm_e (EBasic) |
| ta1_e_int | ThmAIrr | dz_e_int |
| par_e_add_int, par_e_sub_int, ta2_e_add_int | DZAll, ThmARat | dz_e_add_int (moved from DZ/Assembly to DZ/Elementary), dz_e_sub_int |
| par_distInt_add_int, par_distInt_sub_int | DZAll | dz_distInt_* (DZ/Setup) |
| par_convergent_nonneg, par_floor_le_convergent | DZAll | dz_convergent_nonneg, dz_convergent_ge_floor |
| par_den_fract | DZAll | w3_convergent_den_fract |
| ta1_prod_fwd/bwd, ta2_prod_Icc_pos/neg | ThmAIrr, ThmARat | w6_prod_Icc_pos/neg (moved to Orbit) |
| w3_dens_mono | ContFrac | w3_dens_monotone |
| w3_not_terminated_of_irrational | ContFrac | dz_cf_not_terminated (DZ/Continuants) |

Additions: TfShiftBasic.e_ne_zero, TfShiftBasic.star_e, ExpPoly.linearIndependent_tfShift_vertical_of_injective. Imports adjusted accordingly.
Provider/ThmCAeLinearIndependent: statement unchanged; body and imports only (dropped HRTSym.Frozen.ThmCMeasureZero).

Left alone: wrappers that are not exact duplicates (w11_modulation_tfShift, s5_indep_transport, par_convergent_sub_int vs w3_convergent_add_int, l41_prod_fwd/bwd which have a different right-hand side). The sweep was lexical (identical/near-identical signatures), so it may miss duplicates stated differently.

## Line counts (changed files)

| File | before | after |
|---|---|---|
| HRTSym/Infra/AeIndep.lean | 167 | 164 |
| HRTSym/Infra/ContFrac.lean | 665 | 655 |
| HRTSym/Infra/Covariance.lean | 331 | 311 |
| HRTSym/Infra/DZ/Assembly.lean | 344 | 340 |
| HRTSym/Infra/DZ/Elementary.lean | 129 | 128 |
| HRTSym/Infra/DZAll.lean | 402 | 354 |
| HRTSym/Infra/EConstraints.lean | 504 | 386 |
| HRTSym/Infra/ExpPoly.lean | 377 | 374 |
| HRTSym/Infra/FourierCov.lean | 212 | 212 |
| HRTSym/Infra/Lemma41.lean | 470 | 467 |
| HRTSym/Infra/Orbit.lean | 260 | 284 |
| HRTSym/Infra/Reductions.lean | 479 | 470 |
| HRTSym/Infra/StftDecayR.lean | 250 | 130 |
| HRTSym/Infra/TfShiftBasic.lean | 331 | 344 |
| HRTSym/Infra/ThmAIrr.lean | 625 | 582 |
| HRTSym/Infra/ThmARat.lean | 639 | 605 |
| HRTSym/Provider/ThmCAeLinearIndependent.lean | 30 | 29 |
| HRTSym/Provider/ThmCIsCompact.lean | 52 | 52 |
| total | 6267 | 5887 |

## Checks

`tools/lean-gate.sh build` (tail; no sorry warnings):
```
✔ [18597/18625] Built HRTSym.Frozen.ThmA (1.0s)
✔ [18623/18625] Built HRTSym (1.7s)
Build completed successfully (18625 jobs).
```
Scripts:
```
FROZEN-ANCHOR GUARD OK
rc=0
check_duplicate_names: PASSED (90 files)
rc=0
check_lean_modules: PASS (90 Lean files, 0 comparator configurations)
rc=0
```
Axioms (/tmp/dedupe/ax.lean):
```
[lean-gate] waiting for a slot (3 max)...
[lean-gate] slot 1 acquired
'HRTSym.thmA' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thm31' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.corB' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.corCounterexampleConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thmC_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thmC_measure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thmC_dimH_le_one_of_marstrand' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thmC_totallyDisconnected' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.thmC_ae_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.dz_prop21' depends on axioms: [propext, Classical.choice, Quot.sound]
'HRTSym.lemma41' depends on axioms: [propext, Classical.choice, Quot.sound]
```
