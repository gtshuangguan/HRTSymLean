# Slice topology review: slice-C (reviewer tag slice-review-C)

Spans re-read: P L174-L366, L1590-L1832; frozen files ThmC*.lean, CorCounterexampleConfig.lean, Defs/{TfShift,ExtensionFailureSet,BesicovitchCompactSubsets,MarstrandSlicing}.lean; manifest/frozen-anchors.json. FROZEN_FILE/DECL/ANCHOR_ID/ABI/CONTRACT_ID/VERSION of all 8 slice-C anchors (TfShift_v1, ExtensionFailureSet_v1, ThmCIsCompact/MeasureZero/DimH/TotallyDisconnected/AeLinearIndependent_v1, CorCounterexampleConfig_v1) match the manifest exactly.

## 1. Nodes

ext:besicovitch1952 | ACCEPT. Note: manifest has anchor BesicovitchCompactSubsets_v1 but this node is non-anchor with FROZEN_*='-' (consistent with header FROZEN_ANCHORS, which omits it); the frozen docstring cites 'L1736', P has the use at L1708-L1709.
ext:marstrand1954 | ACCEPT. Same remarks as Besicovitch (manifest MarstrandSlicing_v1; docstring cites 'L1740', P L1713-L1716). t<=2 correctly flagged.
sec1#tfshift | ACCEPT
def:E | ACCEPT
sec5#three-points-independent | ACCEPT. Optional: add STATEMENT locators L190-L191 and L334 (also stated there).
def:E#fourth-points | ACCEPT
sec5#tfshift-continuous | ACCEPT
prop:Ebasic.i#closed | ACCEPT
prop:Ebasic.i#bounded | ACCEPT. Note for global review: ext:okoudjou2019.cor2 is pinned only as 'as in the cited result'; P cites [okoudjou2019extension, Cor. 2] without verifying hypotheses (e.g. ||g||=1 normalisation, L1615). Needs a pinned statement before any Lean credit.
prop:Ebasic.i | ACCEPT
prop:Ebasic.ii | ACCEPT
prop:Ebasic.iii#cocycle | ACCEPT (node itself; its only consumer is sec1#counterexample-configs#translation, an inferred edge - see that node). With prop:Ebasic.iii and #span deleted this node is the sole survivor of Prop 5.2(iii); keep it, it keeps the graph reachable only via that inferred edge.
prop:Econstraints.C1 | ACCEPT
prop:Econstraints.C2 | ACCEPT
review:extensions.compact | ACCEPT. EDGE locator cites the prerequisite's own proof site, but Theorem C(1) is Prop 5.2(i) verbatim and has no separate proof, so there is no distinct use site; acceptable.
review:extensions.null#fibre-bound | ACCEPT
review:extensions.null#tonelli | CHANGE: TITLE -> 'Tonelli: Lebesgue measure of E equals integral of the Lebesgue measure of vertical fibres, which is 0'; SOURCE_CONCLUSION -> 'volume(E)=integral over x of volume(E_x) dx = 0 (E_x finite hence Lebesgue-null)'. As written ('fibre cardinalities') the identity is false: P L1700 writes |E|=int|E_x|dx with |E_x| the 1-D Lebesgue measure; the integral of cardinalities would be positive.
review:extensions.null | ACCEPT
review:extensions.dimH#choose-t | CHANGE: DEPS -> '-' and delete EDGE prop:Ebasic.i. The step (P L1704-L1707) uses only dimH E>1, dimH E<=2 and H^t=infinity below dimH; compactness is first invoked in L1707-L1708 ('Since E is compact, Besicovitch...'), i.e. at #besicovitch. NOTE also: 'Textbook' covers t<dimH => H^t=infinity.
review:extensions.dimH#besicovitch | CHANGE: DEPS -> 'review:extensions.dimH#choose-t, prop:Ebasic.i, ext:besicovitch1952'; add EDGE prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1708 | 'Since E is compact' is the hypothesis of Besicovitch's theorem (frozen hBes requires IsCompact K).
review:extensions.dimH#marstrand | ACCEPT
review:extensions.dimH#contradiction | ACCEPT
review:extensions.dimH | ACCEPT
review:extensions.totally-disconnected#compact-connected | ACCEPT
review:extensions.totally-disconnected#projection | ACCEPT
review:extensions.totally-disconnected#graph | CHANGE: DEPS -> 'review:extensions.totally-disconnected#projection, prop:Econstraints.C2'; delete EDGE prop:Econstraints.C1. Injectivity of p on C_J (P L1729-L1731, L1737) is exactly (C2) (at most one vertical line has >=2 points); (C1) is not invoked in L1729-L1742. Surjectivity onto J comes from p(C)=[alpha,beta] (projection edge).
review:extensions.totally-disconnected#chord-ivt | ACCEPT
review:extensions.totally-disconnected#parallel-chords | ACCEPT. Optional: also depend on #graph (points (s,f(s)),(t,f(t)),(x1,f(x1)),(x2,f(x2)) lie in C_J subset E, P L1760); presently only transitive through chord-ivt.
review:extensions.totally-disconnected | ACCEPT
review:extensions.ae-independent#gram-closed | ACCEPT
review:extensions.ae-independent#repeated-null | ACCEPT
review:extensions.ae-independent#fibre-identity | CHANGE: add to NOTE: 'SOURCE_GAP: P L1775-L1781 treats mu_4 ranging over all of R^2, including mu_4 in {mu_1,mu_2,mu_3}. For such mu_4 the Gram determinant of the indexed 4-tuple vanishes (repeated vector) and mu_4 is in E by Lambda_3 subset E (def:E#fourth-points first clause), but def:E#fourth-points\'s iff is only for lambda not in Lambda_3. The Gram criterion is for the indexed family, not for the SET G(g,.). Not written out in the source.' Also SOURCE_CONCLUSION should say 'for mu_1,mu_2,mu_3 distinct'. Edge locators OK.
review:extensions.ae-independent#tonelli | CHANGE: replace DEPS review:extensions.null#tonelli by review:extensions.null (anchor) and re-aim the EDGE: 'fibres have Lebesgue measure zero by the first part of the proof' (P L1781-L1782) consumes the Theorem C(2) conclusion for arbitrary Lambda_3, not the internal Tonelli sub-step. (Transitively equivalent; direct edge should name what is invoked.)
review:extensions.ae-independent | CHANGE: (a) SOURCE_CONCLUSION -> 'the indexed family (pi(mu_i)g)_{i=1..4} is linearly independent for Lebesgue-a.e. mu in (R^2)^4 (hence mu_i distinct); exceptional set may depend on g' (this is the frozen form, Fin 4 -> R x R, LinearIndependent of the family; printed statement says G(g,Lambda)); (b) DEPS -> 'review:extensions.ae-independent#tonelli, review:extensions.ae-independent#gram-closed' with EDGE gram-closed | ...#ae@L1772-L1773,L1788 | the complement of D_g consists of independent tuples by the Gram criterion ('D_g records linear dependence'); that equivalence is invoked at the conclusion, not only for measurability.
sec1#counterexample-configs#translation | CHANGE: NOTE add 'SOURCE_GAP: P L320-L321 does not cite Prop 5.2 or its cocycle remark (L1642-L1643); the edge to prop:Ebasic.iii#cocycle is inferred, not source-invoked. Keep it (it is the only place the unimodular-multiple fact is written), but mark inferred; alternative is DEPS sec1#tfshift with the same gap.' Also state a forward reference (Intro uses Section 5 material).
sec1#counterexample-configs#dilation-covariance | ACCEPT
sec1#counterexample-configs#dilation-real | ACCEPT
sec1#counterexample-configs#image | ACCEPT
sec1#counterexample-configs | ACCEPT

Consumed ext nodes owned elsewhere:
ext:heil1996 | CHANGE (non-blocking): SOURCE_CONCLUSION merges two results (collinear finite sets; any three shifts); P cites it for both (L1598, L1666-L1667) but statements are pinned only as "as in the cited result". Pin exact statement before Lean credit.
ext:linnell1999 | ACCEPT (same pin-down remark).
ext:demeter2012 | CHANGE (non-blocking): pin statement ("(2,2): two distinct parallel lines, two points each, any nonzero L2 window"); P L1667-L1668 cites [demeter2012proof] only, while L218 also cites demeter2010linear. Note it is a full theorem, larger than the frozen dz:prop2.1; per EXTERNAL_POLICY Theorem C(4),(5) (via C2) are not creditable until it is proved or bypassed.
ext:okoudjou2019.cor2 | CHANGE (non-blocking): pin statement; "boundedness of the extension-failure set" is not a usable contract.

## 2. Coverage items

C.def-TaMb | ACCEPT
C.def-gabor-system | ACCEPT
C.hist-conjecture | CHANGE (minor): REASON add that L190-L191 ('systems with at most three distinct shifts are linearly independent') is the same claim as sec5#three-points-independent, whose Sec.5 use sites are modeled.
C.cite-heil1996-conj | ACCEPT
C.oussa-program | ACCEPT
C.classical-positive | ACCEPT
C.overview | ACCEPT
C.thmA-statement | ACCEPT
C.commensurable-remark | ACCEPT
C.symmetric-family | CHANGE: REASON add: shear S_z/symmetric reduction is re-derived and consumed at P L1573-L1581, modeled as sec4#shear (slice B); the Intro copy is duplicate commentary.
C.proof-idea-thmA | ACCEPT
C.restriction-principle | ACCEPT
C.corB-statement | ACCEPT
C.corB-sketch | ACCEPT
C.cex-def-display | ACCEPT
C.cex-image-display | ACCEPT
C.cex-argument | ACCEPT
C.setup-E | ACCEPT
C.thmC-statement | ACCEPT (also notes L339-L340 'Lambda_3 three distinct points'; each anchor carries its own hypotheses).
C.thmC-sketch | ACCEPT
C.outline | ACCEPT
C.sec5-intro | ACCEPT
C.def-E | ACCEPT
C.level-set-remark | ACCEPT
C.prop-Ebasic | CHANGE: DISPOSITION -> 'NODE prop:Ebasic.i, prop:Ebasic.ii; EXCLUDED part (iii)'; REASON -> 'statement of Prop 5.2. Part (iii) (E(g,Lambda_3+nu)=E(g,Lambda_3)+nu, P L1627-L1631) is consumed by no in-scope proof (Theorems A, 3.1, B, C, counterexample corollary); only its proof-internal cocycle remark is used, as prop:Ebasic.iii#cocycle.' The current line lists only iii#cocycle for a statement it does not state.
C.Ebasic-proof-i | ACCEPT
C.Ebasic-proof-ii | ACCEPT
C.Ebasic-proof-iii | CHANGE: DISPOSITION -> 'NODE prop:Ebasic.iii#cocycle; EXCLUDED L1644-L1648 (span identity span G(g,Lambda_3+nu)=pi(nu)V and set identity)'; REASON must say the span/set identities are unconsumed. Current REASON 'cocycle, span identity, set identity' falsely claims all three are modeled.
C.remark-after-Ebasic | ACCEPT
C.prop-Econstraints | ACCEPT
C.Econstraints-proof | ACCEPT
C.thmC-commented | ACCEPT
C.proof-null | ACCEPT
C.proof-dimH | ACCEPT
C.cite-besicovitch | ACCEPT
C.cite-marstrand | ACCEPT
C.proof-td | ACCEPT
C.proof-ae | ACCEPT
C.display-G-D | ACCEPT
C.eq-TonelliD | ACCEPT
C.fig-chords | ACCEPT
C.cite-okoudjou-cor2 | ACCEPT
C.cite-heil-linnell-3pt | ACCEPT
C.cite-heil-collinear | ACCEPT
C.cite-demeter2012 | ACCEPT
C.cite-okoudjou-principle | ACCEPT
C.cite-oussa-dai-sec5 | ACCEPT
C.sec5-heading | ACCEPT
C.intro-heading | ACCEPT

## 3. Missing nodes/items

None required. Judgment on removed container nodes:
- prop:Ebasic and prop:Econstraints (containers): removal CORRECT; every part is its own node (i, ii, C1, C2) and statements/proofs map to them.
- prop:Ebasic.iii and prop:Ebasic.iii#span: removal CORRECT as topology (no consumer: Theorem C proofs L1693-L1788 never use translation covariance of E; the counterexample corollary uses only the cocycle fact). But it is correct ONLY if the coverage records it as EXCLUDED with that reason; currently C.prop-Ebasic and C.Ebasic-proof-iii do not (see changes above). Keep prop:Ebasic.iii#cocycle.

Replacement coverage fragment:

ITEM: C.prop-Ebasic
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1620-L1633
DISPOSITION: NODE prop:Ebasic.i, prop:Ebasic.ii
REASON: statement of Prop 5.2 (i),(ii). Part (iii) L1627-L1631 is covered by C.Ebasic-iii-statement.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.Ebasic-iii-statement
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii@L1627-L1631 and #Ebasic-proof-iii-tail@L1644-L1648
DISPOSITION: EXCLUDED
REASON: translation covariance E(g,Lambda_3+nu)=E(g,Lambda_3)+nu and span identity span G(g,Lambda_3+nu)=pi(nu)V are not consumed by any in-scope proof (Theorems A, 3.1, B, C, counterexample corollary); the cocycle sentence L1642-L1643 is modeled separately as prop:Ebasic.iii#cocycle.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
