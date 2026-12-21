# Global root-closure review 1 (global-review-1)

Reviewer: global-review-1 (fresh; no slice review, no extraction). Inputs read: graph/DEPGRAPH.md, graph/DEPGRAPH_COVERAGE.md, source/arxiv-2607.26878v2-Revision.tex (P), DZ extracted text and rendered PDF p.156, manifest/frozen-anchors.json, HRTSym/Frozen/*.lean and Frozen/Defs/*.lean (statements only). I did not read docs/audits/ or /tmp/graph/ reviewer/extractor material, and did not read any Lean outside Frozen/. No repository file was edited.

Method: I reconstructed each root's four source-statement fields from P/DZ and compared with the node block and the frozen Lean statement. I computed every root's closure from DEPS (no dangling refs; EDGE set equals DEPS set for all 377 edges; 181/181 nodes reachable; `proof_depgraph.py --check` passes silently without `--require-reviewed`). I then simulated the CHANGE fragments below and recomputed the closures.

---------------------------------------------------------------------
## 0. Summary of main findings (ordered by severity)

1. **G-1 (closure over-inclusion, affects frozen roots `review:two-lines` and `Sec6`).** The generalized §2/§3 nodes consumed by §4 still carry n=1 dependencies. Through `sec2#omega -> sec2#relation`, `Sec3#circle-bad-sets/circle-reduce/offcircle-setup -> Sec3#factorization -> sec2#relation`, `subsec3.2#select/subsec3.3#select-points/rem:sequence -> Sec3`, `eq:ch4_ab_modulus`, `subsec3.2#periodicity`, `subsec3.3#Q-polar` and `subsec3.3#boundary-estimate -> subsec3.3#lem-ratio -> Sec3`, the closures of Theorem A (128 nodes) and Lemma 4.1 (79 nodes) contain `sec2#relation-derive` and `sec2#relation-coeffs-nonzero` (both SOURCE_GAP) and the externals `ext:demeter2012` (DZ Thm 1.4) and `ext:heil1996`. Mathematically Theorem A and Lemma 4.1 do not use them. P's §4 uses `eq:ch6_relation`/`lem:vanish`, and Lemma 4.1 allows zero coefficients. Pruning (CHANGE G-1 below) gives Theorem A closure 117 nodes with externals {linnell1999, groc2001, mean-ergodic, niven1966} and Lemma 4.1 closure 71 nodes with externals {niven1966}. All 181 nodes stay reachable.
2. **G-2 (missing OR route for `thm:32`).** P itself says (L265-L268) that Theorem A at n=1 "completes the symmetric (3,2) case". Theorem 3.1 is exactly Theorem A with F={-1,0,1}, b1=b, b2=-b. The graph models only the §3 route, which needs `ext:okoudjou2019.thm6` (DISPUTED, statement unpinned) and `ext:demeter2012` (via `sec2#relation-coeffs-nonzero`). A second route through `review:two-lines` removes both. The graph has 0 ROUTES, and `thm:32` is the only place where P gives two source-supported derivations.
3. **G-3 (external boundary without a hypothesis slot).** Frozen `thmC_totallyDisconnected` has no hypothesis parameter, but its closure rests on `ext:demeter2012` = DZ Theorem 1.4 (full (2,2) theorem) through `prop:Econstraints.C2`. DZ's proof of Thm 1.4 (beyond Prop 2.1) is coverage-excluded (cov:dz-thm1.4-proof, ruling S-1). Likewise `ext:linnell1999` (deep) feeds `thmA`, `thm31`, `corB`, the counterexample corollary and `thmC_ae`. All have `FROZEN_*: -` and EXTERNAL_POLICY requires Lean proof or an author-approved route. This is not a graph error, but it needs an explicit author ruling before dependent credit. See §3(ii) and the unresolved questions in §7.
4. **G-4 (spurious external).** `ext:okoudjou2019.cor4` (DISPUTED) is consumed by `review:real#coefficient-normalization`, but P proves Corollary B in full (L1194-L1200) from three-point independence alone. Drop the edge and the node.
5. **(i) DZ Prop 2.1 premise discharge: verified sound** (see §3(i)), with 3 asserted-but-correct bridges (reduce-mod-one, index-shift, even-index conjugation).
6. Node review B: 6 ACCEPT-or-CHANGE-minor, 1 CHANGE (route), 1 DISPUTE, 1 CHANGE (drop). See §5.

GLOBAL VERDICT at the end of the file.

---------------------------------------------------------------------
## 1. Root identity / statement strength / carriers (Task A, part 1)

All 13 roots in ROOTS/FROZEN_ANCHORS have a manifest entry. The 12 manifest theorem anchors map one-to-one to roots: ThmA_v1, Thm31_v1, CorB_v1, CorCounterexampleConfig_v1, ThmC x5, DZProp21_v1, Lemma41_v1. The roots `sec1#tfshift` and `def:E` map to TfShift_v1 and ExtensionFailureSet_v1. Manifest definitions L2R_v1, E_v1, Translation_v1, Modulation_v1, DistInt_v1, Besicovitch_v1, Marstrand_v1 have no graph node by design (carriers/hypotheses). Every non-anchor has FROZEN_*: -. The manifest SHA-256 and the corpus SHAs in the header match the files.

Per-root reconstruction against source and frozen Lean (hypotheses | quantifiers | conclusion | constants):
- `review:two-lines` vs `thmA`: matches (F nonempty finite subset of Z, a != 0, b1 != b2, g != 0, Finset-subtype family, set of points via `image ∪ {..}`). OK.
- `thm:32` vs `thm31`: matches under ruling W-1 (printed Λ read as Λ_0; ab != 0 gives distinctness). OK.
- `review:real` vs `corB`: real-valued a.e. + g != 0 + abs != 0 (distinctness). OK.
- `sec1#counterexample-configs` vs `corCounterexampleConfig`: α,β != 0 added by D-2 (not printed). I checked the arithmetic: translate by (α,β/2), D(x,y)=(x/2,2y) gives {(0,0),(0,1),(1/2,0),(-α/2,-β)}, so s=1/2, a=-α/2, b=-β, abs != 0. OK.
- Theorem C x5: Λ_3 as a `Finset` with card 3 is the printed "three distinct points". `thmC_ae` uses the indexed family on `Fin 4 → ℝ×ℝ`, which is stronger or equal (it implies distinctness). The frozen product measure is Lebesgue on (R^2)^4. OK. `thmC_dimH` has hBes/hMar as hypotheses (S-3). I checked the frozen Marstrand form (existence of a line with dimH = t-1, for 0<H^t<∞, 1<t<=2). It is the standard form (Mattila 10.10: positive-measure set of lines, with H^t<∞ giving the upper bound). The sup metric on R×R is bi-Lipschitz to Euclidean, so dimH and positivity/finiteness of H^t are unaffected. OK.
- `dz:prop2.1` vs `dz_prop21`: matches DZ p.153 (1)-(5) with ruling D-4 (j from 1). The constants c1,c2 are quantified after α,E,D,δ, which is a faithful explicit reading of DZ's "fundamental parameters". Hypothesis (4) matches "⟨x⟩/N, ⟨x-nα⟩, ⟨x-n/N⟩ >= δ/N". Indexing: Mathlib's 0-indexed `convergent` (den_0 = 1) matches DZ (2) with p_0=0, N_0=1. OK.
- `Sec6` vs `lemma41`: matches (E,D arbitrary, N_k>100, the ratio with t1-product backward over m=-N..-1 and t0-product forward over m=1..N). OK.
- Carriers: `tfShift (a,b) = M_b T_a` with (time, freq) is consistent with P L175-L182 and the D-1 convention. `ℓ`-family vs set: indexed-by-subtype independence equals set independence because π(z)g is injective in z for g != 0 (a=a' forced by L² and then b=b'). Not stated anywhere, but harmless.
- **Manifest observation (no graph change possible; needs a versioned manifest entry if the author cares).** `E_v1` (`HRTSym.e`, e(x)=e^{2πix}) has source range P:470-475. Those lines define {x}, ⟨x⟩ and the CF facts, not e(·). e(x):=e^{2πix} is DZ p.152 (extracted L130). `DistInt_v1` 470-472 is correct. Cosmetic locator only.

---------------------------------------------------------------------
## 2. Global convention / cross-section audit (Task A, remaining parts)

- CONVENTIONS header: consistent with every node I read (pi(a,b)=M_bT_a; (a,b)=(time,freq); normalized Lambda has frequencies ±a with a = ORIGINAL time shift; j from 1 in (3); Λ_0 for Theorem 3.1). The a/v case labels in §3 and §4 are in terms of the original a,b and v=ab; no node mislabels them.
- **§2 → §3/§4 (n=1 → general n).** G-1. The generalized contracts (G1 notes) are right but their DEPS were not pruned. Also, `subsec3.2#select` still has SOURCE_HYPOTHESES "a irrational; v=p/q", while `sec4#case4#select` uses it with q from a=p/q rational and the family indexed by N(2v). Contract wording must be made abstract (see B-fragments).
- **DZ → P.** `prop2.1` (all k in E) = AND of {`dz:prop2.1` (odd k, α in (0,1)), `rem:parity` (even k), `prop2.1#reduce-mod-one` (a>0 arbitrary → {a})}. This is a legitimate conjunction (the three bridges are all needed). The three consumers of the proposition (`eq:circle-bounds` → `Sec3#circle-reduce`, `Sec6#circle-roots`, `sec4#case4#R-ratio` via Sec6) hit the use site. dz:eq1/eq2/eq3 enter `sec2#cf-setup`.
- AND/OR: Graph has no ROUTES. The AND structures I audited are legitimate case conjunctions: `sec4#proof-thmA` over four cases (exhaustive, see (iii)), `sec2#relation-coeffs-nonzero` over (2,2)/lattice cases, `sec5#three-points-independent` over collinear/noncollinear. The only missing OR is G-2.
- Cycles: none (lint clean). New edges in my fragments do not create cycles (checked by simulation).
- EDGE use-site locators: I scripted a check of the 377 edges for the pattern "locator lies inside the prerequisite's own statement range and outside the consumer's". It flagged 28 edges, all of the form theorem→its own proof-step node (e.g. `Sec3 → Sec3#combine-*`, `thm:32 → thm:32#case-split`), where the locator is the consumer's proof region. These are use sites, not prerequisite-site errors. No `EDGE` found citing the prerequisite instead of the consumer. Spot checks of the cross-section edges (`sec4#case2#select → subsec3.2#select` L1426-L1432; `eq:circle-bounds → prop2.1` L676-L684; `Sec6#circle-roots → Sec3#circle-*` L1315-L1323) are at consumer sites.
- Hidden inputs found (all minor, recorded for the Lean workers; none needs a new node): (a) `prop:Ebasic.i#bounded` uses OP19 Cor 2 with normalization ‖g‖=1; E(g,Λ3) is invariant under g → cg, so the normalization is free, but the source never says so. Also Cor 2 has a short direct proof (⟨π(λ)g,h⟩ → 0 as |λ|→∞ for L² g,h), which makes it Lean-feasible rather than a black box. (b) `ext:mean-ergodic` needs ergodicity of the irrational rotation (already noted in the ext node). (c) "nonzero exponential polynomial has null zero set" is named as a textbook step (analytic zeros). OK under EXTERNAL_POLICY.

---------------------------------------------------------------------
## 3. Targeted questions

### (i) dz:prop2.1 premises at the P consumers (odd k, 0<α<1, condition (3)): **discharged, correct**
P applies the proposition with α = a, an arbitrary irrational a>0 (and with α = 2v in §4 case (4)), and to all k in E (any parity). Premise by premise:
- **0<α<1.** `prop2.1#reduce-mod-one` (PROPOSED): a and θ={a} have the same denominators N_k at the same index (the recurrence for denominators is independent of the integer part), the same ⟨x-na⟩ and the same products (e(an)=e(θn)). Correct, and E,D transfer unchanged. ACCEPT.
- **(3) for E,D.** The same N_k ⇒ identical (3) for θ. Correct.
- **k odd.** For even k, `rem:parity`: β=1-θ. I recomputed the denominators. If θ=[0;a1,a2,...] with a1>=2, then N'_{j+1}=N_j(θ) for j>=0 (index shift +1); if a1=1, then N'_j=N_{j+1}(θ) for j>=1 (shift -1). Both shifts flip the parity. Condition (3) at the shifted index: shift -1 holds with D'=D (minimum over a subset of the original indices); shift +1 holds with D'=D·a1 (the new minimum includes r_0 = 1/a1, and min_{j>=1} r_j <= r_1 <= 1, so r_k <= D·min_{j>=1} r_j <= D·a1·r_0). So "increasing D if necessary" is true, the new D' depends only on α, and `rem:parity#index-shift`'s SOURCE_GAP is a benign omission. The conjugation identity and the grid permutation (|e(x)-e(αn)| = |e(y)-e(βn)|, y={-x}; ⟨y⟩=⟨x⟩, ⟨y-nβ⟩=⟨x-nα⟩; n/N ↦ -n/N is a permutation mod 1) are correct. Separation hypothesis (4) is preserved including the ⟨x⟩/N clause.
- **N_k>100, δ<1/100, x in [0,1], constants independent of k,N,x.** Supplied at each use: δ=min{1/200, ε/(24C_a)} (Sec3), min{1/200, ε/(12dC_a)} (Sec6); N in N(a) means k in E, N_k>100.
- **Constant order.** Frozen order (α,E,D,δ first, then c1,c2) is what the consumers need (p1,p2 independent of N and t, depend on δ and the data of α).
- **Remaining soft spot (not a topology error).** The Lean consumer must produce P's all-k statement from the frozen odd-k, α in (0,1) statement via the three bridge nodes; none of the three has a source proof, so each is an assertion-level SOURCE_GAP to be proved in Lean. `ai-bound` for i=1 (a1 not bounded by D·M under the j>=1 reading) is correctly recorded (constant depends on α).

### (ii) Theorem C: closure and externals per part (computed)
| anchor | #nodes | externals in closure | frozen hypothesis slot? |
|---|---|---|---|
| C.1 `review:extensions.compact` | 8 | `ext:okoudjou2019.cor2` (boundedness) | none; must be proved in Lean (a short direct proof exists, see §2) |
| C.2 `…null` | 13 | `ext:heil1996` (collinear) + cor2 | none |
| C.3 `…dimH` | 17 | besicovitch1952, marstrand1954 (as hBes/hMar) + heil1996 + cor2 | hBes, hMar only; Heil and cor2 still need Lean proofs |
| C.4 `…totally-disconnected` | 18 | **`ext:demeter2012` (DZ Thm 1.4)** + heil1996 + cor2 | none for Thm 1.4 → G-3 |
| C.5 `…ae-independent` | 21 | heil1996 + **linnell1999** (three-point independence via `sec5#three-points-independent`) + cor2 | none |

Each part has a structurally complete closure (no missing steps found: compactness via closed+bounded; null via fibres ≤3 and Tonelli; dimH via choose-t/Besicovitch/Marstrand/contradiction with C1; TD via compact-connected, projection, graph (C2), chord/IVT with C1, parallel chords with C2; ae via Gram-closed, repeated-null, fibre-identity, Tonelli with C.2). Not part of the closure and consistent with P L347-L348: no Theorem C part uses Theorem A. `thmC_dimH` needs `dimH E <= 2` (so t<=2) to apply the t<=2 Marstrand form; NOTE only.
Route remark for C.4 (outside the paper, so SOURCE_GAP if adopted): a (2,2) configuration is the |F|=2 case of Theorem A after a symplectic affine reduction (vertical lines, scaling), so Theorem A + metaplectic covariance (shear is a chirp; making slopes vertical needs the Fourier transform) is a possible bypass of DZ Thm 1.4. This is an author/orchestrator decision.

### (iii) Theorem A: nonvanishing and four-case split: **complete**
- `lem:vanish` discharges both premises that Sec6 and the cases need: P_n≢0 and d1d2≠0. `nonzero-PQ`: if one side ≡0, nontriviality plus distinct frequencies (a>0, b>0) make the other side ≢0, so g=0 a.e. (zeros are null). `one-coefficient`: exactly one d_σ≠0 leaves the support inside {(0,ka)}∪{(1,σv)}, which lies in the full-rank lattice [[0,1],[a,σv]]Z^2 (checked: column (0,a) gives (0,ka), column (1,σv) gives (1,σv)); Linnell closes it.
- Consumers: `sec4#good-set` (lem:vanish, eq:ch6_relation), `sec4#case2#select`, `sec4#case3#points`, `sec4#case4#R-ratio` all list lem:vanish; Sec6's hypotheses a>0 irrational are given by cases (2),(3) (a irrational) and (4) (frequency 2v=2ab irrational since a rational nonzero and b irrational).
- Case split exhaustive: (1) b∈Q; else a∈Q: (4); else v∈Q: (2); else (3). `sec4#proof-thmA` conjoins all four.
- Reduction chain to the frozen statement: normalization (a,b>0 by time reflection and relabeling), `sec4#subsystem` (n>=1 chosen with F⊂[-n,n]), `sec4#shear`. After G-1 the chain contains no §2/§3 n=1 assumption.
- `eq:ch6_relation` derivation is not written in P (SOURCE_GAP, recorded). It follows the same grouping as sec2#relation-derive and presents no new difficulty.

---------------------------------------------------------------------
## 4. Issue verdicts (proposed correction fragments)

CHANGE: Sec3#circle-bad-sets DEPS: `Sec3#circle-measure-Ca` (delete `Sec3#factorization` and its EDGE; the contract is for an arbitrary root ρ_j=e^{2πi s_j}; the root's supplier is `Sec3#combine-delta` for n=1 and `Sec6#factor` for general n)
CHANGE: Sec3#circle-reduce DEPS: `Sec3#circle-bad-sets` (delete `Sec3#factorization` and its EDGE)
CHANGE: Sec3#offcircle-setup DEPS: `sec2#cf-setup` (delete `Sec3#factorization` and its EDGE)
CHANGE: sec2#omega DEPS: `-` (delete `sec2#relation` and its EDGE; the contract is generic in (P_*,Q); n=1 consumers `subsec3.2`, `subsec3.3`, `eq:ch4_ab_modulus`-users already list `sec2#relation`; §4 supplies via `sec4#good-set → lem:vanish, eq:ch6_relation`)
CHANGE: eq:ch4_ab_modulus DEPS: `sec2#good-set` (delete `sec2#relation` and EDGE; reword SOURCE_HYPOTHESES to "a.e. recurrence g P_* = g(.-1) Q on S+Z, P_*,Q as supplied by the consumer")
CHANGE: subsec3.2#periodicity DEPS: `sec2#good-set` (delete `sec2#relation` and EDGE; only the two-term form of Q and positivity on S+Z are used)
CHANGE: subsec3.3#Q-polar DEPS: `-` (delete `sec2#relation` and EDGE; d1,d2≠0 are supplied by `sec2#relation` at the n=1 claim `subsec3.3` and by `lem:vanish` at `sec4#case3#points`)
CHANGE: subsec3.2#select DEPS: `sec2#good-set, rem:sequence` (delete `Sec3` and EDGE); SOURCE_HYPOTHESES: replace "a irrational; v=p/q ..." by "q in N; N' infinite subset of N; measurable sets P(N) in [0,1], |P(N)|>=1-epsilon, for N in N'; |S|>0, epsilon<|S|/2" (it is used by `sec4#case4#select` with q from a=p/q rational and N'=N(2v))
CHANGE: subsec3.3#select-points DEPS: `subsec3.3#choose-n` (delete `Sec3` and EDGE)
CHANGE: rem:sequence DEPS: `eq:L2decay` (delete `Sec3` and EDGE; N-independence of C1,C2 is supplied by `Sec3` through `subsec3.2#lower-bound`/`subsec3.3#lem-ratio` for n=1 and by `Sec6` through `sec4#case*` for general n)
CHANGE: subsec3.3#boundary-estimate DEPS: `subsec3.3#orbit-identities, sec2#good-set, subsec3.3#select-points` (delete `subsec3.3#lem-ratio` and its EDGE; the premise "eq:lem-ratio with C2" is supplied by the consumer)
CHANGE: subsec3.3 DEPS: add `subsec3.3#lem-ratio` with EDGE locator `subsec:3.3@L1109-L1116` ("n=1 supplier of the ratio premise of boundary-estimate")
CHANGE: subsec3.2 DEPS: add `Sec3` with EDGE locator `subsec:3.2@L956-L958` (n=1 supplier of C2 and of the family P(N_l) for `subsec3.2#select`)
(Effect, verified by simulation: Theorem A closure 128→117 nodes, externals {demeter2012, groc2001, heil1996, linnell1999, mean-ergodic, niven1966} → {groc2001, linnell1999, mean-ergodic, niven1966}; Lemma 4.1 closure 79→71, externals {demeter2012, heil1996, linnell1999, niven1966} → {niven1966}; `thm:32` closure unchanged at 104; all 181 nodes still reachable; no cycle.)

CHANGE: thm:32 add alternative routes (needs author route ruling): set `DEPS: -`, `ROUTES: thm:32#route-sec3, thm:32#route-thmA`. New `KIND: route` nodes, `ROUTE_FOR: thm:32`: `thm:32#route-sec3` with the current DEPS list `sec2#normalization, thm:32#case-split, subsec3.1, subsec3.2, subsec3.3, thm:32#case-a-rational`; `thm:32#route-thmA` with `DEPS: review:two-lines`, EDGE `review:two-lines | source/arxiv-2607.26878v2-Revision.tex#intro-thmA-remark@L265-L268 | "When n=1, the theorem completes the symmetric (3,2) case"`, NOTE: instance F={-1,0,1}, b1=b, b2=-b; Λ_0 has five distinct points since ab≠0. No cycle: `review:two-lines` does not depend on `thm:32`.
CHANGE: thm:32 SOURCE_QUANTIFIERS/NOTE: record that the §3 route covers the case a∈Q only through `ext:okoudjou2019.thm6` (and `sec2#relation-coeffs-nonzero` pulls in `ext:demeter2012`), and that the same case is also a specialization of `sec4#case4` at n=1 (so route-thmA is a source-supported complete alternative).
CHANGE: review:real#coefficient-normalization DEPS: `sec5#three-points-independent` (replace `ext:okoudjou2019.cor4, ext:heil1996, ext:linnell1999`; delete the Cor 4 EDGE; EDGE `sec5#three-points-independent | source#review:real-discussion@L1171-L1176 | each 3-subset of the four distinct points is independent, so the coefficient of T_s g and the other coefficients are nonzero`). Then delete node `ext:okoudjou2019.cor4` and coverage cite:okoudjou2019.cor4 → EXCLUDED ("attribution of the name 'restriction principle' at L287/L1171-L1172; the argument is proved at L1194-L1200").
CHANGE: ext:groc2001.metaplectic (orchestrator discretion; optional): narrow the contract to the shear case actually used at L1573-L1581, i.e. U_z g(t)=e^{πi z t²}g(t), U_z π(a,b) U_z^{-1} = c π(a,b+za), |c|=1, and reclassify as a textbook computation (step) rather than the general SL_2(R) metaplectic theorem; otherwise Lean workers are committed to formalizing all of SL_2. The dilation/translation uses in the counterexample corollary are already separate steps.
DISPUTE: header EXTERNAL_POLICY / external boundary: policy text says every external "must be proved in Lean or bypassed by an author-approved route" and only Besicovitch/Marstrand are hypotheses. The closure leaves `ext:demeter2012` (DZ Thm 1.4; C.4 only, after G-1/G-2 it no longer reaches Thm 3.1, Cor B, Cor cex or Theorem A) and `ext:linnell1999` (A, 3.1, B, cex, C.5) as unconditional dependencies of frozen anchors with no hypothesis slot. Record an explicit author ruling per external (formalize, new versioned hypothesis anchors as for S-3, or route). Until then no dependent should be credited. (Unresolved question U-1.)

---------------------------------------------------------------------
## 5. Node review (Task B)

prop2.1#reduce-mod-one | ACCEPT
  Reconstruction: α irrational >0 and θ={α}: same N_k at same index, same ⟨x-nα⟩, same products. Statement matches the use at L666-L684 (a>1 possible; ε-case a=2v). DEPS `-` is correct. Consumers (`sec2#cf-setup`, `prop2.1`, `rem:parity`) already list it.

thm:32#case-a-rational | CHANGE
  The statement is correct (for a∈Q, any b>0). But its only support is `ext:okoudjou2019.thm6`, whose statement cannot be pinned from P (L267-L269 only says Thm 6 was under "arithmetic and, in one case, real-valuedness hypotheses"), and the node's quantification over all rational a is read by complement. Fix: make it a member of `thm:32#route-sec3` only (see §4) and keep the alternative `thm:32#route-thmA` (which covers it with no OP19 input). If the author prefers to keep one route, instead re-point the node to `sec4#case4` at n=1 (a rational, b irrational) plus `subsec3.1` (b rational), but note that `sec4#case4` is a "contradiction given relation" claim, so the cleanest is route-thmA.

sec4#case1#lattice | ACCEPT
  b=p/q, p∈N, q∈N: (0,ka)=(0,(kq)(a/q)), (1,±v)=(1,±p·(a/q)); lattice diag(1,a/q)Z² is full rank since a>0; the point count (2n+3) differs from `subsec3.1#lattice`, so a separate node is correct.

dz:prop2.1#Cl-def | CHANGE
  Statement matches DZ p.156 (rendered): C_l := {M_l^{3/2} ≤ |j| ≤ M_{l+1}^{3/2} : ‖u + c_l j/M_l‖ ≳ M^{1/2}M_l^{-1/2}}. Problem: it is a dependency leaf (dashboard lists it) although it uses (M_l,c_l) of `dz:prop2.1#cf-ratio` and a constant K that must be fixed ≥ 2× the constant of `dz:prop2.1#shift-bound` (otherwise `frac-stability` is false: no integer crossing). Fix: DEPS: `dz:prop2.1#cf-ratio, dz:prop2.1#shift-bound`, and put into SOURCE_QUANTIFIERS/CONSTANT_SCOPE "K fixed after the shift-bound constant, before Cl-count/frac-stability". No cycle (`shift-bound` depends on `convergent-approx`, `eq12`).

dz:prop2.1#small-N | CHANGE
  The substantive gap is real and the argument is correct. I verified it: for 100<N<200 all residues are within distance 1/2<=100/N of x−np/N. Per factor r_n=|e(x)−e(αn)|/|e(x)−e(np/N)|: lower bound >= (4δ/N)/π (numerator by ⟨x−nα⟩>=δ/N, denominator <= π); upper bound <= 1+π/(2δ) (denominator >= 4δ/N, which needs ⟨x−np/N⟩>=δ/N, i.e. the third clause of (4) transported through n↦np mod N). Product over <200 factors is within [(cδ)^199,(C/δ)^199]; benchmark |e(Nx)−1| in [4δ,2]. Fix: DEPS add `dz:prop2.1#coprime-perm` (the permutation n↦np mod N is what transfers (4) to np/N). Keep PROPOSED→REVIEWED after this.

dz:prop2.1#A-empty | CHANGE
  First clause (A empty when Nδ<=100) is correct (n≠n_i ⇒ dist>100/N). Second clause (Nδ>100 but M_1^{3/2}>=Nδ: empty near range, l0 base case M_0:=1) is correct provided M_1=a_k<=D·M, which is `dz:prop2.1#ai-bound` (valid for i>=2 under the j>=1 reading; the constant depends on α for i=1). Fix: DEPS add `dz:prop2.1#ai-bound`, or (preferred) split: keep the Nδ<=100 clause here and move the base-case clause into `choose-l0` with the dependency `ai-bound`. Consumers `choose-l0`, `eq11`, `exp-sum-bounded`, `assembly` already depend on it.

eq:ch6_relation | CHANGE
  Right shape (relation for Λ̂_n; dependence ⇒ g P_n = g(.-1) Q with d_i = −(coefficients of (1,±v)); coefficients not all zero) and right decision to drop the n=1 `sec2#relation` edge. Missing from the contract: SOURCE_HYPOTHESES must include "0≠g∈L²(R) (the dilated window, renamed g), a,b>0, v=ab", and CONSTANT_SCOPE "c_k,d_1,d_2 independent of t". Keep the derivation as SOURCE_GAP (not printed). Then promote PROPOSED→REVIEWED.

ext:okoudjou2019.thm6 | DISPUTE
  Hypotheses unpinned in the corpus; keep DISPUTED, do not credit; consumed only through `thm:32#case-a-rational` (to be confined to route-sec3).

ext:okoudjou2019.cor4 | CHANGE
  Remove (G-4): P proves Corollary B directly from three-point independence (L1194-L1200); the printed "restriction principle" is the name of that argument. After the removal edit, delete the node (it would be unreachable) and exclude the coverage item.

---------------------------------------------------------------------
## 6. Coverage items with COVERAGE_STATUS PROPOSED (12)

A.prop21.reduce-mod-one | ACCEPT (maps to the node above; locator L509-L512 covers L510 "put θ={α}")
B-sec4-case1-lattice | ACCEPT
B-corB-discussion-bridge | ACCEPT (L1150-L1161 maps to `sec4#shear`; note it is also the source of the metaplectic equivalence used for the shear at L1573-L1581; see optional ext:groc narrowing)
B-corB-discussion-tail | ACCEPT (EXCLUDED is right: scope remark that U_A g need not stay real)
B-sec3-heading | ACCEPT (EXCLUDED heading/framing sentence)
B-vanish-intro | ACCEPT (EXCLUDED heading plus the remark that zero coefficients are allowed; duplicates `rem:notuniform`)
C.Ebasic-iii-statement | ACCEPT (EXCLUDED is right: E(g,Λ_3+ν)=E(g,Λ_3)+ν is not consumed by any in-scope proof; only the cocycle sentence L1642-L1643 is, and it is a node)
cite:okoudjou2019.thm6 | CHANGE (SOURCE locator should add P:L267-L269 and L855-L859 as in the node; status stays DISPUTED/unreviewed until the route ruling)
cite:okoudjou2019.cor4 | CHANGE (cited lines L1135 are wrong; it is cited at L287 and L1171-L1172; DISPOSITION → EXCLUDED per CHANGE in §4)
cite:demeter2010 | ACCEPT (EXCLUDED: attribution of the name "conjugate trick" at L988; the identity is proved at L1043-L1052)
cite:groc2001.metaplectic | CHANGE (locator "L1128" is wrong: the cite is at L1157, and the use at L1580-L1581; optional narrowing as in §4)
cite:mean-ergodic | ACCEPT (L996-L1003 correct; hidden ergodicity premise recorded in the ext node)

---------------------------------------------------------------------
## 7. Unresolved questions for the author

U-1. External boundary (G-3): for `ext:demeter2012` (C.4), `ext:linnell1999` (A, 3.1, B, cex, C.5), `ext:heil1996` and `ext:okoudjou2019.cor2`: formalize in Lean, new hypothesis anchors, or route? In particular is the bypass of DZ Thm 1.4 for C.4 through Theorem A (|F|=2) plus symplectic reductions acceptable?
U-2. Route ruling for `thm:32` (G-2): approve `thm:32#route-thmA` (P L265-L268) as an alternative route?
U-3. Manifest `E_v1` source range (cosmetic; e(x) is defined in DZ p.152, not P:470-475).

---------------------------------------------------------------------
GLOBAL VERDICT: PASS_WITH_CHANGES
