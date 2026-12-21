# graph-review-6: review of the graph-writer-5 route nodes and amendments (2026-12-21)

## Verdicts
- ACCEPT: AMEND-R3 + prop:Ebasic.i#bounded#r3; AMEND-R4-C1 + prop:Econstraints.C1#r4; AMEND-R4-C2 + prop:Econstraints.C2#r4;
  AMEND-R5 + review:extensions.ae-independent#r5; AMEND-R7 + subsec3.3#choose-n#r7; their 5 coverage items.
  Checked: statement fields equal the owner's, source locators match the text, DEPS against the Lean proof.
  Notes (non-blocking): R-3 STFT decay and R-4 unitary covariance lemmas are folded into the route nodes.
  R-5 proves its own n-point version of #gram-closed from sec5#tfshift-continuous.
- REJECT R-1 (AMEND-R1, thm:32#r1, item route:R-1:thm:32): duplicate of the reviewed thm:32#route-thmA
  (same owner, same DEPS [review:two-lines], same mathematics), which already encodes R-1.
  Fix: delete the three unaccepted records. The old node's NOTE "pending author (SG) ruling" is stale.
- REJECT R-2 (AMEND-R2, review:two-lines#r2, item): DEPS omit the case (3) argument (choose-n, select-points,
  conjugate identity, orbit/boundary estimates) that R-2 invokes and ta1_caseB uses, and cases (2), (4).
  Fix (edit the proposed node): DEPS = sec4#normalization, eq:ch6_relation, lem:vanish#nonzero-PQ,
  sec4#good-set, sec4#case2, sec4#case3, sec4#case4, subsec3.2#periodicity, subsec3.2#block-cancel, rem:sequence
  (with matching EDGEs), together with the lem:vanish amendments below.
- REJECT R-6 (AMEND-R6, review:real#r6, item): DEPS omit review:real#conjugate-eliminate, the main case
  (all of R-6's text is about the degenerate cases; corB_of_thm31 conjugates and eliminates).
  Fix: add that DEP, and amend conjugate-eliminate as below.

## Owners' printed-proof DEPS: must be fixed before the graph is called ready
DEPS are conjunctive, so ADD_ROUTES alone makes route AND printed externals both required. A new author writes, per owner,
a printed-proof route node <owner>#printed (ADD_ROUTES) and DROP_DEPS:
| owner | DROP_DEPS from owner | printed route DEPS |
| review:two-lines | sec4#shear | sec4#shear |
| prop:Ebasic.i#bounded | ext:okoudjou2019.cor2 | ext:okoudjou2019.cor2, def:E |
| prop:Econstraints.C1 | ext:heil1996 | ext:heil1996, prop:Ebasic.ii |
| prop:Econstraints.C2 | ext:demeter2012 | ext:demeter2012, prop:Ebasic.ii |
| review:extensions.ae-independent | ...#tonelli, ...#gram-closed | ...#tonelli, ...#gram-closed |
| review:real | review:real#coefficient-normalization | coefficient-normalization |
| subsec3.3#choose-n | ext:mean-ergodic | ext:mean-ergodic |
Further amendments without a new route:
- review:real#conjugate-eliminate: DROP review:real#coefficient-normalization (under R-6 the nonzero coefficient is a case
  assumption; the printed route keeps the node).
- sec4#good-set, sec4#case2#select, sec4#case3#points, sec4#case4#R-ratio: DROP lem:vanish, ADD lem:vanish#nonzero-PQ
  where absent (printed proof still consumes lem:vanish through sec4#proof-thmA).
Simulation (/tmp/gr6_sim.py): with these changes and the approved route chosen at each owner, the only externals
reached from the roots are Besicovitch, Marstrand and Niven. The simulation does not run the linter's cycle check.

## LEAN_* corrections (made in place)
1. rem:parity#index-shift: LEAN_REF par_ratio_pos (positivity only) -> par_even_unit.
2. eq:ch6_relation: w11_ae_of_not_li (unnormalized) -> w11_core, PROVED_HELPER_BY_ROUTE.
3. sec2#omega: ta2_frame -> decaySet_exists.
4. review:real#coefficient-normalization: PROVED_HELPER_BY_ROUTE -> REPLACED_BY_ROUTE, ref '-'.
5. review:extensions.ae-independent#gram-closed: w8_isClosed_slice -> w8_measurableSet_dependenceSet; note fixed.
6. dz:prop2.1#exp-sum-bounded: PROVED_HELPER -> PROVED_HELPER_BY_ROUTE.
7. dz:prop2.1#est7, review:extensions.null#fibre-bound: LEAN_NOTE records the weaker statement proved.
More than 25 other mappings (anchors, DZ, sections 3-4, Theorem C) read against declaration statements: status kept.

## Gates (--require-complete-coverage --require-all-reachable)
--write-dashboard rc=1; --check rc=1; --require-reviewed --check rc=1.
rc=1 causes: AMEND-R1/R2/R6 left with REVIEWER '-' (rejected). The dashboard was not rewritten and is stale.
--require-reviewed also lists the 3 rejected nodes and items, and the already DISPUTED ext:okoudjou2019.thm6 and its item.
On a temp copy with the three reviewers filled, --write-dashboard and --check pass (rc=0).

## Round 2 (2026-12-21)

ACCEPT (REVIEWER graph-review-6): review:two-lines#r2, review:real#r6, seven <owner>#printed nodes,
AMEND-R2, R6, P1..P7, R6-CE, R2-V1..V4, coverage items R-2, R-6 and 7 printed. No rejects.

- R-1 duplicate deleted; thm:32#route-thmA encodes R-1.
- d1 d2 != 0 (writer caveat a): no missing dependency. It is a case premise (case3#points records "Q two-term"),
  discharged by lem:vanish at sec4#proof-thmA and by the case split in r2. Sec6 on R needs only R != 0.
  Effective closure of r2 has one external, ext:niven1966 (no Linnell).
- Wording fixed by reviewer in two EDGE rationales (V3, V4): both said nonzero-PQ supplies d1 d2 != 0; it does not.
- Judgement call: r2 has no node for general (F,a,b1,b2) -> normalized relation with a phase. Accepted as folded into
  the route node (same treatment as R-3/R-4 lemmas), recorded in its NOTE. My round-1 DEPS list omitted it too.
  The Lean bypass of ext:groc2001.metaplectic is a direct computation (w11_core).
- Non-blocking source-field gaps: review:real#conjugate-eliminate SOURCE_HYPOTHESES lack (c2,c3)!=(0,0) (now in NOTE);
  sec4#good-set SOURCE_HYPOTHESES say d1 d2 != 0 but only Q != 0 is used; r2 applies case (3) without b irrational
  (stated by R-2).
- NOTEs fixed: AMEND-R2..R7, r2, sec4#case3#points, subsec3.3#Q-polar, conjugate-eliminate; EXTERNAL_POLICY wording.

Gates: --write-dashboard rc=0; --check rc=0; --require-reviewed --check rc=1, only
ext:okoudjou2019.thm6 (DISPUTED) and its item cite:okoudjou2019.thm6.
thm6 stays in the root closure through the alternative thm:32 -> thm:32#route-sec3 -> thm:32#case-a-rational
(not a #printed node); it is not used under the chosen routes. Chosen-route externals: Niven, Besicovitch, Marstrand.
