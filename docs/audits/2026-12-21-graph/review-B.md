# Topology review — reviewer slice-review-B — slice-B (P L842-L1588) + writer ext:* nodes
Method: refute-first against raw P text (line numbers = source/arxiv-2607.26878v2-Revision.tex) and frozen statement files; DEPGRAPH.md blocks only (no extractor packets, no non-Frozen Lean).
Frozen anchors thm:32 / review:real / Sec6 / review:two-lines: FROZEN_FILE, FROZEN_DECL, FROZEN_ANCHOR_ID, FROZEN_ABI_SHA256, CONTRACT_ID/VERSION all match manifest/frozen-anchors.json (checked programmatically). Graph STATEMENT_SOURCE ranges are tighter than manifest `source.range` (847-849 vs 847-850; 289-296 vs 289-297; 1253-1271 vs 1253-1270; 235-243 vs 234-244); the graph ranges are the correct ones (\end{thm}=849, \end{reviewcor}=296, \end{lemma}=1271, samepage 234/244) — no action, informational.

Global finding G1 (referenced below): "same argument as Section 3 / Section 2" edges. Many Section-4 nodes (sec4#normalization, eq:ch6_relation, sec4#good-set, sec4#case1, sec4#case2#*, sec4#case3#*, sec4#case4#select/#orbit/#P-cancel) depend on Section-2/3 nodes whose printed SOURCE_HYPOTHESES/CONCLUSION are about the concrete n=1 objects (P, Lambda, Sec3's P(N)) while the consumer needs the same step for P_n, Lambda^_n, Sec6's P_n(N) (P L1426, L1433-36, L1452-58, L1465-69, L1505-31, L1532). The consumer's premises are therefore not discharged by the cited node's actual statement. Fix: generalize the contracts of the reused nodes (sec2#normalization, sec2#relation, sec2#omega/sec2#good-set [slice A], subsec3.1#lattice, subsec3.2#select/#orbit/#block-cancel, subsec3.3#select-points/#orbit-identities/#boundary-estimate) to an abstract "P_*, 𝒫_*(N)" form (P_* = any function nonvanishing on S+Z with |P_* g(t)|=|Q g(t-1)|, 𝒫_*(N) any family with measure >=1-eps and ratio bound C2) — or add explicit step nodes for the P_n/Lambda^_n versions. Items tagged [G1] below are CHANGE for this reason.

## 1. Node verdicts (slice-B)
thm:32 | CHANGE: (a) replace DEPS entry ext:okoudjou2019.thm6 by a new node thm:32#case-a-rational (block in §3) whose ROUTES are two route nodes (route A: ext:okoudjou2019.thm6; route B: in-paper proof via sec4#proof-thmA at n=1, i.e. Lambda_1=Lambda_0, a rational/b irrational is sec4#case4 and b rational is subsec3.1/sec4#case1). Reason: P L267-269 says OP19 Thm 6 treated symmetric (3,2) "under arithmetic and, in one case, real-valuedness hypotheses"; P never says OP19 covers every a∈Q for all complex g, and ext:okoudjou2019.thm6 has placeholder hypotheses "as in the cited result" (vacuous edge). Route B is an unprinted-but-immediate in-paper derivation (sec4#case4 NOTE already observes it) => needs author ruling before use (route policy). (b) NOTE: add "SOURCE_GAP: which cases OP19 settles is not printed (L858-860)". (c) KIND/ABI fields fine.
thm:32#case-split | CHANGE: NOTE only — SOURCE_CONCLUSION "exactly one" is stronger than needed/printed; replace by "every a,b>0 lies in at least one of R0..R3 (R0 := a rational, the residual regime attributed to OP19 by complement, L857-860)". Keep SOURCE_GAP.
eq:ch4_ab_modulus | ACCEPT
subsec3.1#lattice | CHANGE [G1]: SOURCE_CONCLUSION is only for the 5-point Lambda; sec4#case1 consumes the analogue Lambda^_n ⊂ Z×(a/q)Z (L1411-1420). Generalize to "for any finite F⊂Z, {(0,ka):k∈F}∪{(1,±v)} ⊂ Z×(a/q)Z" or add node sec4#case1#lattice (block in §3).
subsec3.1 | CHANGE: SOURCE_HYPOTHESES omits the printed heading hypothesis "a∉Q" (L868); add "a irrational (printed in heading; unused in the proof, L870-886)" and keep NOTE.
subsec3.2#periodicity | ACCEPT
subsec3.2#select | CHANGE [G1]: add to SOURCE_HYPOTHESES "v=p/q, p,q coprime (q defines the residue classes, L891,L910-915)"; generalize 𝒫(N_l) from Sec3 to "family of sets with measure>=1-eps" so that sec4#case2#select (P_n(N) from Sec6) and sec4#case4#select (Q(N) from Sec6, N(2v)) legitimately consume it.
subsec3.2#orbit | CHANGE [G1]: state for abstract P_* (see G1); consumers sec4#case2#lower-bound, sec4#case4#orbit use P_n.
subsec3.2#block-cancel | CHANGE [G1]: state for an arbitrary q-periodic positive function (used for Q here/case2 and for P_n in case4, "roles exchanged" — sec4#case4#P-cancel EDGE note).
subsec3.2#lower-bound | ACCEPT (with G1 generalization of its deps)
subsec3.2 | ACCEPT
subsec3.3#Q-polar | ACCEPT
subsec3.3#choose-n | ACCEPT
subsec3.3#select-points | CHANGE [G1]: generalize P(N)/Sec3 to the abstract family (sec4#case3#points uses P_n(N)/Sec6, L1452-55).
subsec3.3#lem-ratio | ACCEPT
subsec3.3#conjugate-identity | CHANGE: remove ext:demeter2010 from DEPS (and its EDGE). The identity 2v(t1+m-j)+θ'=-(2v(t0+j)+θ')+2n' and |Q(t1+m-j)|=|Q(t0+j)| are fully derived in P L1043-1052; L988-990 only attributes the name "conjugate trick". The dependency is unnecessary and would force Lean to prove/bypass an external result (EXTERNAL_POLICY). Put the citation in NOTE; make coverage item B-cite-demeter2010 EXCLUDED (attribution) and delete ext:demeter2010 (else it is unreachable).
subsec3.3#orbit-identities | CHANGE [G1] (generalize P, Sec3-family; reused with P_n, sec4#case3#boundary-estimate L1465-69).
subsec3.3#boundary-estimate | CHANGE [G1] (same). Also add EDGE to subsec3.3#select-points (m, N>m fixed, L1097-1100) — currently only transitive.
subsec3.3 | ACCEPT
review:real#coefficient-normalization | CHANGE: SOURCE_CONCLUSION: the proof (L1194) assumes c1,c2,c3 all nonzero and this is exactly justified, since every 3-subset of the four distinct points {(0,0),(0,1),(s,0),(a,b)} is independent (L1598 / ext:heil1996, ext:linnell1999): if any c_i=0 the relation becomes a dependence among three distinct shifts, and T_s g's coefficient is 1 after normalization. So replace "(c2,c3)≠(0,0)" and the SOURCE_GAP by "all of c1,c2,c3 nonzero (each 3-subset independent)". Fix EDGE rationale for ext:linnell1999: it covers noncollinear triples (full-rank lattice), ext:heil1996 the collinear triple — not "three-point (collinear)". ext:okoudjou2019.cor4 consumption is not visible in the printed argument (L1171-1172 only names it); mark NOTE "SOURCE_GAP: role of OP19 Cor.4 not derivable from the printed text; the dependence-normalization follows from 3-point independence alone".
review:real#conjugate-eliminate | CHANGE: STATEMENT_SOURCE should also cover the printed sketch L1173-L1181 ("Normalizing ... subtracting the complex conjugate relation eliminates g(·-s)..."); currently only L1195-1200. Hypothesis fine.
review:real | ACCEPT (FROZEN_* match manifest; statement fields match L289-296 and HRTSym.corB: g real a.e., s a b with a·b·s≠0, 4-point finset)
eq:lambdan | ACCEPT
sec4#normalization | CHANGE [G1]: its only dep sec2#normalization is the n=1 statement; either generalize sec2#normalization to Lambda_n or drop the edge and prove self-contained.
eq:ch6_relation | CHANGE [G1]: dep sec2#relation is n=1 (P,Q fixed form); the source gives no derivation (SOURCE_GAP already noted) — make the SOURCE_GAP explicit in NOTE as "SOURCE_GAP:" and generalize sec2#relation-derive or add a P_n version.
Sec6#factor | ACCEPT
Sec6#circle-roots | CHANGE: DEPS/EDGE cite Sec3 (the lemma), but the source consumes the *constructions inside Sec3's proof* (L1313-1316 "the construction in the proof of Lemma Sec3"): the bad set B_{δ,j,N}, |B|<=12C_aδ, and the p_2<=Π<=p_1 bounds. Sec3's statement gives neither. Replace Sec3 by Sec3#circle-measure-Ca, Sec3#circle-bad-sets, Sec3#circle-reduce, eq:circle-bounds (slice-A nodes exist; they transitively give dz:prop2.1). Note Sec3's own NOTE explicitly leaves this decision to slice B. [G1-flavour: those Sec3 nodes are stated for the specific ρ_j of P; generalize to arbitrary |ρ|=1.] EDGE locator L1315-1323 is correct.
Sec6#offcircle-roots | CHANGE: replace Sec3 by eq:offcircle-ratio-2 (its SOURCE_CONCLUSION is exactly e^{-4L_j}<=ratio<=e^{4L_j}, L1328-1340); the Sec3 lemma statement is not what is used. Cross-slice defect for slice A: Sec3#offcircle-setup writes L_j=||phi_j||_inf but P L694 (and L1326) has L_j=||phi_j'||_inf.
Sec6#assemble | ACCEPT
Sec6 | CHANGE (statement fields only; FROZEN_* fine): CONSTANT_SCOPE says C1,C2 "may depend on degree (rem:notuniform)" — not in the printed lemma (L1253-1271 says: depending only on ε, a, coefficients). Replace by "C1,C2 depend only on ε, a, c_k (and on the fixed admissible E,D of D-4, as in HRTSym.lemma41 where ∃C₁C₂ follows E,D); not on N". Also add "E infinite, D>0 as in sec2#cf-setup" to hypotheses or state that Lean's E is arbitrary (stronger). NOTE "Sec3 is the n=1 case" is fine but should not be turned into a Sec6→Sec3 edge.
rem:notuniform | ACCEPT (node itself). Consumer edges: low-priority CHANGE — remove rem:notuniform from DEPS of sec4#case2#select and sec4#case3#points (Sec6's printed hypothesis is only P_n≢0, so zero coefficients are already allowed; the remark adds no obligation). If reachability requires it, keep a single edge from sec4#proof-thmA.
lem:vanish#nonzero-PQ | ACCEPT
lem:vanish#one-coefficient | ACCEPT
lem:vanish | ACCEPT
sec4#good-set | CHANGE [G1]: dep sec2#good-set is the n=1 construction (Omega built from P,Q of Section 2). Add direct EDGE to eq:L2decay (decay is independent of P_n) and generalize sec2#omega/sec2#good-set to arbitrary nonzero exponential polynomials P_*,Q, or add a Section-4 omega/S step.
sec4#case-split | ACCEPT
sec4#case1 | CHANGE [G1]: edge subsec3.1#lattice does not state the Lambda^_n inclusion (see subsec3.1#lattice); use generalized lattice node or new sec4#case1#lattice.
sec4#case2#select | CHANGE [G1] + optional removal of rem:notuniform edge (see above).
sec4#case2#lower-bound | ACCEPT (with G1 on deps)
sec4#case2 | ACCEPT
sec4#case3#points | CHANGE [G1]: edges to subsec3.3#choose-n/#select-points/#conjugate-identity are n=1 statements; the d1d2≠0 premise of Q-polar is discharged at n=1 by sec2#relation but here only by lem:vanish (already an edge; but subsec3.3#Q-polar → sec2#relation is the wrong discharge). Optional rem:notuniform removal.
sec4#case3#boundary-estimate | ACCEPT (with G1)
sec4#case3 | ACCEPT
sec4#case4#R-ratio | CHANGE: minor — SOURCE_HYPOTHESES "epsilon<|S|/2" belongs to sec4#case4#select (S is not an input of the Sec6 application); remove from this node. Edges Sec6, lem:vanish, sec2#cf-setup correct (R=d1e^{2πi(2v)t}+d2 is Sec6's P_1 with c_{-1}=0,c_0=d2,c_1=d1; |Q|=|R|).
sec4#case4#select | ACCEPT (with G1)
sec4#case4#orbit | ACCEPT (with G1)
sec4#case4#P-cancel | ACCEPT (with G1; P_n q-periodic because a=p/q is stated in-line at L1475-76 and is part of this node)
sec4#case4#Q-lower | ACCEPT
sec4#case4 | ACCEPT
sec4#proof-thmA | CHANGE: STATEMENT_SOURCE points at the definition eq:lambdan (L1218-1225); the conclusion is printed at L1565-1567 ("no nontrivial dependence exists for \hat\Lambda_n, and hence none exists for \Lambda_n"). Set STATEMENT_SOURCE to eq:lambdan@L1218-L1225 plus ...@L1565-L1567, and note the statement is implicit (no printed theorem).
sec4#subsystem | ACCEPT
sec4#shear | CHANGE: the equivalence "G(g,Λ) independent iff G(U_A g, Λ̃) independent" and the cite [Groc2001, §9.4] are printed only at L1150-1161 (Section 3 discussion) and invoked at L1580-81 as "Metaplectic covariance therefore gives". Coverage marks L1137-1167 EXCLUDED, so the consumed bridge is uncovered. Add L1150-L1161 to STATEMENT_SOURCE and make the ext:groc2001.metaplectic EDGE locator L1157 (citation site) as well as L1580-1581 (use). Also the ext conclusion should state "unitary U_A with π(Az)=c(z)U_Aπ(z)U_A^{-1}, |c|=1" so that independence transfers.
review:two-lines | ACCEPT (FROZEN_* match; hypotheses/quantifier order match L235-243 and HRTSym.thmA)

## 2. Writer-added ext:* nodes (EXTRACTOR orchestrator-session-01R5qLAr)
All nine have SOURCE_HYPOTHESES/SOURCE_QUANTIFIERS = "as in the cited result" — not source-statement fields; no consumer can discharge premises against them. Each needs concrete statements (or the EXTERNAL_POLICY cannot be applied).
ext:demeter2012 | CHANGE: fill from DZ text L113: "Theorem 1.4. Conjecture 1.1 holds for all (2,2) configurations" (verified present in source/demeter-zaharescu-2012-jmaa.extracted.txt); hypotheses: nonzero g∈L2(R), any 4 distinct points, two on each of two parallel lines.
ext:heil1996 | CHANGE: P L215-216/L190 attributes to HRT: collinear configurations (finite, any g≠0) and systems with ≤3 distinct shifts (L190, L1598 cites both heil1996 and linnell1999 for three points). State both; remove "any three" if only collinear is in HRT96 and attribute noncollinear triples to linnell1999.
ext:linnell1999 | CHANGE: state "g∈L2(R)\{0}, Λ finite subset of a full-rank lattice A·Z² (A∈GL2(R)) ⇒ G(g,Λ) linearly independent" (consumed with that exact form at L882-885, L1388-90, L1418-20).
ext:okoudjou2019.thm6 | DISPUTE: conclusion "independent under arithmetic (and in one case real-valuedness) hypotheses" is vacuous; P does not state its hypotheses (L267-269, L857-860). Cannot be consumed as "a rational" without stating the exact hypotheses; see thm:32 CHANGE (route).
ext:okoudjou2019.cor2 | ACCEPT as slice-C/other consumer (not in slice B); conclusion "boundedness of E(g,Λ3)" consistent with P L1637-1639 ("Boundedness follows from [Cor 2]") — but fill the premises (g≠0, three distinct points).
ext:okoudjou2019.cor4 | DISPUTE: "restriction principle for real-valued windows" is the writer's guess; P (L1171-72) only says "the restriction principle of [OP19, Cor.4]". Quote what is printed, or drop the node if review:real#coefficient-normalization no longer consumes it (see above).
ext:demeter2010 | DISPUTE: unnecessary (see subsec3.3#conjugate-identity); delete node and edge, keep citation as attribution.
ext:groc2001.metaplectic | CHANGE: add precision (see sec4#shear): metaplectic unitary U_A for A∈SL2(R) with π(Az)=(unimodular scalar)·U_A π(z) U_A^{-1}; P L1157.
ext:mean-ergodic | ACCEPT with CHANGE: statement must say "for an irrational rotation R of the circle and f,h∈L2: (1/H)Σ_{n<H} <f∘R^n,h> → ∫f∫h", which is what gives the |S|² limit at L997-1004 (needs ergodicity of irrational rotation, hidden premise); SOURCE_GAP minor already noted at subsec3.3#choose-n.

## 3. Coverage ITEMs (slice-B)
B-thm32-stmt | ACCEPT
B-sec3-intro | CHANGE: REASON should add "residual regime R0 (a rational) read by complement; OP19's coverage of it is unverified (SOURCE_GAP)".
B-eq-ch4-modulus | ACCEPT
B-cite-okoudjou-thm6 | CHANGE: DISPOSITION NODE thm:32#case-a-rational (new) rather than thm:32.
B-subsec31 | ACCEPT
B-cite-linnell-31 | ACCEPT
B-eq-q-periodic | ACCEPT
B-sec32-select | ACCEPT
B-eq-4.1.2 | ACCEPT
B-sec32-block | ACCEPT
B-sec32-lower | ACCEPT
B-sec33-Qpolar | ACCEPT
B-cite-demeter2010 | CHANGE: DISPOSITION EXCLUDED, REASON "attribution of the name 'conjugate trick'; identity proved at L1043-1052".
B-sec33-step1a | ACCEPT
B-sec33-step1b | ACCEPT
B-eq-lem-ratio | ACCEPT
B-sec33-conj | ACCEPT
B-eq-ch5 | ACCEPT
B-sec33-boundary | ACCEPT
B-corB-discussion-scope | CHANGE: split. L1137-L1149 EXCLUDED (scope remarks, noncollinear reduction); L1150-L1161 (translation invariance; metaplectic equivalence displayed at L1153-1161; cite Groc §9.4 at L1157) -> NODE sec4#shear (consumed at L1580-81); L1162-L1167 EXCLUDED (U_A g need not be real; scope).
B-corB-discussion-restriction | ACCEPT (conjugate-eliminate to cover L1173-1181, see node)
B-cite-okoudjou-cor4 | ACCEPT (conditional on cor4 role, see above)
B-corB-stmt | ACCEPT
B-corB-proof | ACCEPT
B-sec4-intro | CHANGE: REASON — L1209-1217 contains substantive claims ("estimates apply to each factor", "Q still has two terms") that are realized by Sec6/cases; EXCLUDED is fine, but also says the remark "for incommensurably spaced collinear points ... need not admit this representation" (out of scope remark) — state both.
B-eq-lambdan | ACCEPT
B-sec4-normalization | ACCEPT
B-eq-ch6-relation | ACCEPT
B-sec6-stmt | ACCEPT
B-sec6-proof-factor | ACCEPT
B-eq-factored | ACCEPT
B-sec6-proof-circle | ACCEPT
B-sec6-proof-offcircle | ACCEPT
B-cite-offcircle-ref | CHANGE: DISPOSITION NODE Sec6#offcircle-roots with explicit edge to eq:offcircle-ratio-2 (not Sec3).
B-sec6-proof-assemble | ACCEPT
B-rem-notuniform | ACCEPT
B-vanish-stmt | ACCEPT
B-vanish-proof1 | ACCEPT
B-vanish-proof2 | ACCEPT
B-cite-linnell-vanish | ACCEPT
B-thmA-setup | ACCEPT
B-thmA-case1 | ACCEPT
B-thmA-case2 | ACCEPT
B-thmA-case3 | ACCEPT
B-eq-Qratio | ACCEPT
B-thmA-case4-setup | ACCEPT
B-eq-ch6-backward | ACCEPT
B-thmA-case4-cancel | ACCEPT
B-thmA-case4-final | ACCEPT
B-thmA-exhaust | ACCEPT
B-thmA-subsystem | ACCEPT
B-thmA-shear | ACCEPT
B-cite-groc | CHANGE: REASON says "cited in P at L1161" — the citation is at L1157; also the cited bridge is consumed (not "only scope remark"), see sec4#shear.
B-thmA-stmt | ACCEPT
B-cite-linnell-thmA | ACCEPT

## 4. Missing items / nodes (full schema)

ITEM: B-sec3-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3@L842-L846
DISPOSITION: EXCLUDED
REASON: Section heading, label and one-sentence framing ("we focus on the proof ... (3,2) configurations"); no mathematical content beyond thm:32 (L847-849).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-vanish-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:degen@L1365-L1366
DISPOSITION: EXCLUDED
REASON: Heading plus remark that Sec6 allows zero coefficients (duplicates rem:notuniform and Sec6 hypothesis P_n not identically 0).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-corB-discussion-bridge
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1150-L1161
DISPOSITION: NODE sec4#shear
REASON: Translation invariance and metaplectic equivalence G(g,Λ)⇔G(U_A g,Λ̃) with citation Groc2001 §9.4 (L1157); invoked at L1580-1581.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
(replaces the L1150-L1161 part of B-corB-discussion-scope)

NODE: thm:32#case-a-rational
KIND: step
TITLE: Residual regime R0 (a rational, any b≠0, a,b>0) of Theorem 3.1
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L858-L860
CONTRACT_ID: B.thm32.caseA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L^2(R); normalized Lambda with a,b>0, a rational, v=ab
SOURCE_QUANTIFIERS: forall nonzero g; forall a in Q, b>0
SOURCE_CONCLUSION: G(g,Lambda) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: route:thm32-a-rational-okoudjou, route:thm32-a-rational-sec4
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: P attributes this regime only implicitly to OP19 ("cases settled in", L859). Route B is NOT printed as an alternative for Theorem 3.1; requires author route ruling. thm:32 DEPS: replace ext:okoudjou2019.thm6 by this node.

NODE: route:thm32-a-rational-okoudjou
KIND: route
TITLE: Route A: cite OP19 Theorem 6 for a rational
(STATEMENT/PROOF_SOURCE: sec3-intro@L858-L860; CONTRACT_ID B.thm32.caseA.routeA; DEPS: ext:okoudjou2019.thm6, requires ext node with concrete hypotheses; ROUTE_FOR: thm:32#case-a-rational; EXTRACTOR slice-B; other fields as standard)

NODE: route:thm32-a-rational-sec4
KIND: route
TITLE: Route B: Theorem A-type argument at n=1 (Lambda_1=Lambda_0)
(STATEMENT_SOURCE: eq:lambdan@L1218-L1225, PROOF_SOURCE: sec4#proof-thmA@L1393-L1566; CONTRACT_ID B.thm32.caseA.routeB; DEPS: subsec3.1, sec4#case4, sec4#good-set, lem:vanish, sec4#normalization, eq:ch6_relation; ROUTE_FOR: thm:32#case-a-rational; EXTRACTOR slice-B — note acyclic: no sec4 node depends on thm:32)

NODE: sec4#case1#lattice
KIND: step
TITLE: Lambda^_n lies in the full-rank lattice Z×(a/q)Z when b=p/q
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417
CONTRACT_ID: B.sec4.case1.lattice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: b=p/q, q in N, a>0, v=ab=ap/q; Lambda^_n={(0,ka):-n<=k<=n} cup {(1,v),(1,-v)}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Lambda^_n subset Z x (a/q)Z (full rank since a>0)
CONSTANT_SCOPE: none
DEPS: sec4#normalization
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417 | form of Lambda^_n
(then sec4#case1 DEPS: sec4#case1#lattice, ext:linnell1999 instead of subsec3.1#lattice; remaining fields standard, EXTRACTOR slice-B)

## 5. Five most important findings
1. [thm:32 / ext:okoudjou2019.thm6] The residual regime "a rational" is attributed to OP19 only by complement; P L267-269 says OP19 treated (3,2) under arithmetic and "in one case real-valuedness" hypotheses, and the ext node has placeholder hypotheses. The edge is unverifiable and possibly insufficient for complex g. Section 4 case (4)+case (1)/subsec3.1 at n=1 proves the regime in-paper => model as route (needs author ruling).
2. [G1] Section-4 nodes consume Section-2/3 nodes whose contracts are n=1-specific (P,Lambda,Sec3 P(N)); the "same argument" edges don't discharge the P_n/Lambda^_n premises (sec4#normalization, eq:ch6_relation, sec4#good-set, sec4#case1/2/3/4 edges to subsec3.x). Generalize contracts or add P_n nodes; also rem:sequence's premise is stated for Sec3's C1,C2 only.
3. [Sec6#circle-roots, Sec6#offcircle-roots] Edges go to the Sec3 lemma, but the source uses the internal constructions (bad sets, eq:circle-bounds, eq:offcircle-ratio-2) — re-point to those slice-A nodes (and thereby to dz:prop2.1). Slice-A defect: L_j defined with ||phi_j|| instead of ||phi_j'||.
4. [sec4#shear / coverage] The metaplectic-covariance bridge used at L1580-81 is only printed at L1150-1161, which coverage EXCLUDES; fix coverage/locators; ext:groc2001.metaplectic must state unimodular-phase covariance.
5. [ext nodes] All nine writer-added ext nodes have placeholder hypotheses ("as in the cited result"); ext:demeter2010 is an unnecessary dependency of subsec3.3#conjugate-identity (identity derived in P); ext:okoudjou2019.cor4's role in review:real is not derivable from the text, and the printed argument gives all three coefficients nonzero from 3-point independence (review:real#coefficient-normalization conclusion understated).
Frozen-anchor FROZEN_* fields for thm:32, review:real, Sec6, review:two-lines: all match the manifest.
