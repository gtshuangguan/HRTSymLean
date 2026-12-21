# Packet slice-C

Extractor: slice-C. Source: P (sha256 01e7bf1b...). Ranges read: P L174-L366, L1590-L1832 (+ L1150-L1202 not read; owned by slice B).

## 1. Node blocks

NODE: ext:besicovitch1952
KIND: external
TITLE: Besicovitch subset theorem (compact sets of infinite H^t measure contain compact subsets of positive finite H^t measure)
STATEMENT_SOURCE: external:besicovitch1952#subset-theorem
PROOF_SOURCE: external:besicovitch1952#proof
CONTRACT_ID: ext.besicovitch1952
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K compact subset of the plane; t>=0; H^t(K)=infinity
SOURCE_QUANTIFIERS: for all K,t
SOURCE_CONCLUSION: exists compact K' subset K with 0<H^t(K')<infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen form: HRTSym.BesicovitchCompactSubsets (sup metric on R x R, ruling D-3). Cited at P L1708-L1709. Consumed by review:extensions.dimH#besicovitch; discharged as an explicit hypothesis hBes of the frozen anchor (ruling S-3).

NODE: ext:marstrand1954
KIND: external
TITLE: Marstrand slicing theorem (existence form)
STATEMENT_SOURCE: external:marstrand1954#slicing
PROOF_SOURCE: external:marstrand1954#proof
CONTRACT_ID: ext.marstrand1954
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K compact planar set; 1<t<=2; 0<H^t(K)<infinity
SOURCE_QUANTIFIERS: for all K,t
SOURCE_CONCLUSION: exists line ell with dimH(K cap ell)=t-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen form: HRTSym.MarstrandSlicing (existence form, Mattila Thm 10.10 cited in the frozen docstring). Cited at P L1713-L1716. Discharged as explicit hypothesis hMar of the frozen anchor (ruling S-3). Source states it without the restriction t<=2; the frozen form includes t<=2.

NODE: sec1#tfshift
KIND: definition
TITLE: Time shift, modulation and time-frequency shift pi(a,b)=M_b T_a
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#def-pi@L175-L177
PROOF_SOURCE: -
CONTRACT_ID: paper.def.pi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b real numbers; g function on R
SOURCE_QUANTIFIERS: a,b in R
SOURCE_CONCLUSION: T_a g(t)=g(t-a); M_b g(t)=exp(2 pi i b t) g(t); pi(a,b)=M_b T_a with (a,b)=(time,frequency) (pi defined at L332 and L1596)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/Defs/TfShift.lean
FROZEN_DECL: HRTSym.tfShift
FROZEN_ANCHOR_ID: TfShift_v1
FROZEN_ABI_SHA256: 7e880080a72aa8c64be9363614d031692cb9bebaa80f616c86cfad2f6bfd5d0c
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Second statement locators: L332-L334 and L1596. Frozen carrier L2R and defs translation/modulation are not separate graph nodes. Gabor system G(g,Lambda)={M_b T_a g} (L178-L181) is notation recorded in each consumer statement.

NODE: def:E
KIND: definition
TITLE: Extension-failure set E(g,Lambda_3)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#def-E@L1604-L1613
PROOF_SOURCE: -
CONTRACT_ID: paper.def.E
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points; V=span G(g,Lambda_3)
SOURCE_QUANTIFIERS: g, Lambda_3 fixed; then lambda ranges over R^2
SOURCE_CONCLUSION: E(g,Lambda_3)={lambda in R^2 : pi(lambda)g in V}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/Defs/ExtensionFailureSet.lean
FROZEN_DECL: HRTSym.extensionFailureSet
FROZEN_ANCHOR_ID: ExtensionFailureSet_v1
FROZEN_ABI_SHA256: a9cc216133f76b363e45ea5f7bff18c6ed820c492129703c6e825341e32eb83c
DEPS: sec1#tfshift
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#tfshift | source/arxiv-2607.26878v2-Revision.tex#def-E@L1608-L1608 | E is defined through pi(lambda)g and V=span of pi(mu)g
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark at L1610-L1612 (E contains Lambda_3, remaining points are the dependent fourth points) is modeled as def:E#fourth-points.

NODE: sec5#three-points-independent
KIND: claim
TITLE: Three distinct time-frequency shifts are linearly independent (dim V = 3)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#three-points@L1596-L1602
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#three-points@L1596-L1602
CONTRACT_ID: paper.sec5.threePoints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: G(g,Lambda_3) is linearly independent, hence dim span G(g,Lambda_3)=3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:heil1996, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: ext:heil1996 | source/arxiv-2607.26878v2-Revision.tex#three-points@L1597-L1598 | cited for HRT conjecture with three distinct points
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#three-points@L1597-L1598 | cited with heil1996 for HRT conjecture with three distinct points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Also stated at L190-L191 and L334 and reused at L1775-L1776 (fibre identity). Actual three-point cases: collinear by Heil et al., noncollinear by Linnell; ext nodes are owned by other slices.

NODE: def:E#fourth-points
KIND: claim
TITLE: Points of E beyond Lambda_3 are exactly the dependent fourth points
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#fourth-points@L1610-L1612
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#fourth-points@L1610-L1612
CONTRACT_ID: paper.def.E.fourthPoints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points; lambda in R^2
SOURCE_QUANTIFIERS: g, Lambda_3, lambda
SOURCE_CONCLUSION: Lambda_3 subset E and, for lambda not in Lambda_3, lambda in E iff G(g,Lambda_3 union {lambda}) is linearly dependent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E, sec5#three-points-independent
ROUTES: -
ROUTE_FOR: -
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#fourth-points@L1610-L1612 | unfolds membership pi(lambda)g in V
EDGE: sec5#three-points-independent | source/arxiv-2607.26878v2-Revision.tex#fourth-points@L1610-L1612 | dependence of the four vectors forces the new vector into the span only because the first three are independent
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted in the definition without proof; the direction 'dependent implies in V' needs three-point independence (not mentioned in the sentence).

NODE: sec5#tfshift-continuous
KIND: claim
TITLE: lambda -> pi(lambda)g is continuous R^2 -> L2(R)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#continuity@L1636-L1637
PROOF_SOURCE: -
CONTRACT_ID: paper.sec5.tfshiftContinuous
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R)
SOURCE_QUANTIFIERS: g
SOURCE_CONCLUSION: the map lambda -> pi(lambda)g is continuous from R^2 to L2(R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#tfshift
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#tfshift | source/arxiv-2607.26878v2-Revision.tex#continuity@L1636-L1637 | continuity statement is about the map lambda -> pi(lambda)g
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: continuity asserted without proof at L1636 and L1772-L1773 (strong continuity of time-frequency shifts; density of continuous compactly supported functions).

NODE: prop:Ebasic.i#closed
KIND: step
TITLE: E is closed (zero set of continuous distance function)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-closed@L1636-L1637
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-closed@L1636-L1637
CONTRACT_ID: paper.propEbasic.i.closed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is closed in R^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E, sec5#tfshift-continuous
ROUTES: -
ROUTE_FOR: -
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-closed@L1636-L1637 | E is the zero set of lambda -> dist(pi(lambda)g,V)
EDGE: sec5#tfshift-continuous | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-closed@L1636-L1636 | continuity of the distance map follows from continuity of lambda -> pi(lambda)g; V finite-dimensional hence closed
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses: V finite dimensional hence closed, so dist(x,V)=0 iff x in V (textbook).

NODE: prop:Ebasic.i#bounded
KIND: step
TITLE: E is bounded (Okoudjou-Heil-Sherwood extension principle Corollary 2)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
CONTRACT_ID: paper.propEbasic.i.bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is bounded
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E, ext:okoudjou2019.cor2
ROUTES: -
ROUTE_FOR: -
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638 | boundedness is of the set E
EDGE: ext:okoudjou2019.cor2 | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638 | cited for boundedness
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Hypotheses of the cited corollary (e.g. normalisation of g) are not verified in the source; consumer should check at formalization.

NODE: prop:Ebasic.i
KIND: claim
TITLE: Prop 5.2(i): E is compact
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1620-L1624
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1636-L1638
CONTRACT_ID: paper.propEbasic.i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is compact
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.i#closed, prop:Ebasic.i#bounded
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i#closed | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1636-L1637 | closedness
EDGE: prop:Ebasic.i#bounded | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1637-L1638 | boundedness; Heine-Borel in R^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:Ebasic.ii
KIND: claim
TITLE: Prop 5.2(ii): any m>=4 distinct points of E give a dependent Gabor system
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1625-L1626
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1639-L1640
CONTRACT_ID: paper.propEbasic.ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points; m>=4; lambda_1..lambda_m distinct points of E
SOURCE_QUANTIFIERS: g, Lambda_3, m, points
SOURCE_CONCLUSION: G(g,{lambda_1..lambda_m}) is linearly dependent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E
ROUTES: -
ROUTE_FOR: -
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1639-L1640 | each pi(lambda_j)g lies in V by membership in E; V has dimension at most three so m>=4 vectors are dependent
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only dim V<=3 (span of three vectors) is needed, not three-point independence.

NODE: prop:Ebasic.iii#cocycle
KIND: step
TITLE: pi(lambda+nu) is a unimodular multiple of pi(nu)pi(lambda)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-cocycle@L1642-L1643
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-cocycle@L1642-L1643
CONTRACT_ID: paper.propEbasic.iii.cocycle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: lambda,nu in R^2
SOURCE_QUANTIFIERS: lambda,nu
SOURCE_CONCLUSION: exists c with abs(c)=1 and pi(lambda+nu)=c pi(nu)pi(lambda)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#tfshift
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#tfshift | source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-cocycle@L1642-L1643 | commutation relation computed from pi=M T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted without computation (M_b T_a relations).

NODE: prop:Ebasic.iii#span
KIND: step
TITLE: span G(g,Lambda_3+nu)=pi(nu)V
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-span@L1644-L1646
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-span@L1644-L1646
CONTRACT_ID: paper.propEbasic.iii.span
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points; nu in R^2
SOURCE_QUANTIFIERS: g, Lambda_3, nu
SOURCE_CONCLUSION: span G(g,Lambda_3+nu)=pi(nu)V
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.iii#cocycle
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.iii#cocycle | source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii-span@L1644-L1646 | unimodular scalars do not change spans, pi(nu) is linear
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:Ebasic.iii
KIND: claim
TITLE: Prop 5.2(iii): E(g,Lambda_3+nu)=E(g,Lambda_3)+nu
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1627-L1631
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1642-L1648
CONTRACT_ID: paper.propEbasic.iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points; nu in R^2
SOURCE_QUANTIFIERS: g, Lambda_3, nu
SOURCE_CONCLUSION: E(g,Lambda_3+nu)=E(g,Lambda_3)+nu
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E, prop:Ebasic.iii#cocycle, prop:Ebasic.iii#span
ROUTES: -
ROUTE_FOR: -
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1647-L1648 | membership unfolded for both sets
EDGE: prop:Ebasic.iii#cocycle | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1642-L1647 | pi(lambda+nu)g is a unimodular multiple of pi(nu)pi(lambda)g; it lies in pi(nu)V iff pi(lambda)g in V since pi(nu) is injective
EDGE: prop:Ebasic.iii#span | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1644-L1648 | identifies the span of the translated three-point system
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:Ebasic
KIND: proposition
TITLE: Proposition 5.2 (basic properties of E)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1620-L1633
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1635-L1649
CONTRACT_ID: paper.propEbasic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3 (and nu, m in parts)
SOURCE_CONCLUSION: (i) E compact; (ii) any m>=4 distinct points of E are dependent; (iii) translation covariance
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.i, prop:Ebasic.ii, prop:Ebasic.iii
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1623-L1632 | conjunction of the three parts
EDGE: prop:Ebasic.ii | source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1623-L1632 | conjunction of the three parts
EDGE: prop:Ebasic.iii | source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1623-L1632 | conjunction of the three parts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Container; downstream consumers use the parts. Part (iii) is not consumed by any later proof in this slice.

NODE: prop:Econstraints.C1
KIND: claim
TITLE: (C1) every line meets E in at most three points
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1659-L1659
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
CONTRACT_ID: paper.propEconstraints.C1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3, line ell
SOURCE_CONCLUSION: card(E cap ell)<=3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:heil1996, prop:Ebasic.ii
ROUTES: -
ROUTE_FOR: -
EDGE: ext:heil1996 | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1667 | four collinear points generate an independent Gabor system
EDGE: prop:Ebasic.ii | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1669-L1670 | four points of E would give a dependent system, contradiction
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:Econstraints.C2
KIND: claim
TITLE: (C2) for each direction at most one line contains two or more points of E
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1660-L1661
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
CONTRACT_ID: paper.propEconstraints.C2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3, direction
SOURCE_CONCLUSION: for each direction at most one line in that direction contains >=2 points of E
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:demeter2012, prop:Ebasic.ii
ROUTES: -
ROUTE_FOR: -
EDGE: ext:demeter2012 | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1667-L1668 | two distinct parallel lines with two points each form a (2,2) configuration with independent Gabor system
EDGE: prop:Ebasic.ii | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1669-L1670 | such four points of E would give a dependent system, contradiction
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Four distinct points arranged in pairs on two parallel lines are extracted from two parallel lines each with at least two points of E (routine).

NODE: prop:Econstraints
KIND: proposition
TITLE: Proposition 5.3 (constraints on E)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1656-L1663
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1665-L1671
CONTRACT_ID: paper.propEconstraints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: (C1) and (C2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Econstraints.C1, prop:Econstraints.C2
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1658-L1662 | conjunction of C1 and C2
EDGE: prop:Econstraints.C2 | source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1658-L1662 | conjunction of C1 and C2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Container.

NODE: review:extensions.compact
KIND: theorem
TITLE: Theorem C(1): E(g,Lambda_3) is compact
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L338-L345
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1636-L1638
CONTRACT_ID: paper.thmC.compact
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: for all g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is compact
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCIsCompact.lean
FROZEN_DECL: HRTSym.thmC_isCompact
FROZEN_ANCHOR_ID: ThmCIsCompact_v1
FROZEN_ABI_SHA256: 463c31358fa76fceaf78a6a9d741b2ca392ffd2789576dc6ff61cda21be9d188
DEPS: prop:Ebasic.i
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof@L1636-L1638 | compactness is exactly Prop 5.2(i)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor is one of five independent anchors (ruling S-2). The theorem env label review:extensions is not itself a node; its five conclusions are the anchors.

NODE: review:extensions.null#fibre-bound
KIND: step
TITLE: Vertical fibres of E have at most three points; E Borel
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-fibres@L1694-L1698
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-fibres@L1694-L1698
CONTRACT_ID: paper.thmC.null.fibres
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3, x in R
SOURCE_CONCLUSION: E compact hence Borel and each vertical fibre E_x has at most three points
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.i, prop:Econstraints.C1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#null-fibres@L1694-L1694 | compact implies Borel, needed for Tonelli
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#null-fibres@L1697-L1698 | vertical line meets E in at most three points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.null#tonelli
KIND: step
TITLE: Tonelli: Lebesgue measure of E equals integral of fibre cardinalities, which is 0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701
CONTRACT_ID: paper.thmC.null.tonelli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: volume(E)=integral over x of card(E_x) dx = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.null#fibre-bound
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.null#fibre-bound | source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701 | countable (finite) fibres have measure zero; Tonelli on the Borel set E
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Tonelli textbook; fibre measure of a finite set is 0.

NODE: review:extensions.null
KIND: theorem
TITLE: Theorem C(2): E(g,Lambda_3) has Lebesgue measure zero
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L338-L345
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null@L1693-L1701
CONTRACT_ID: paper.thmC.null
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: for all g, Lambda_3
SOURCE_CONCLUSION: volume(E(g,Lambda_3))=0
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCMeasureZero.lean
FROZEN_DECL: HRTSym.thmC_measure_zero
FROZEN_ANCHOR_ID: ThmCMeasureZero_v1
FROZEN_ABI_SHA256: 20e7f65779b56f5f8c8d5bb1176c1d1cbd818f97259c96b634fd7f27b5ae1a36
DEPS: review:extensions.null#tonelli
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.null#tonelli | source/arxiv-2607.26878v2-Revision.tex#null@L1698-L1701 | the displayed Tonelli computation is the proof
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.dimH#choose-t
KIND: step
TITLE: If dimH E>1 choose 1<t<dimH E, so H^t(E)=infinity (t<=2)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-choose@L1704-L1707
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-choose@L1704-L1707
CONTRACT_ID: paper.thmC.dimH.chooseT
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3 (indirect: assume dimH E>1)
SOURCE_CONCLUSION: exists t with 1<t<dimH E, t<=2, H^t(E)=infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.i
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#dimH-choose@L1707-L1708 | compactness of E is used for Besicovitch (and its subsets for Marstrand)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Textbook: t<dimH implies H^t=infinity. SOURCE_GAP (minor): t<=2 (needed for frozen Marstrand form) follows from dimH(E)<=2 in the plane; not stated.

NODE: review:extensions.dimH#besicovitch
KIND: application
TITLE: Apply Besicovitch: compact K subset E with 0<H^t(K)<infinity
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1712
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1712
CONTRACT_ID: paper.thmC.dimH.besicovitch
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; 1<t<=2 with H^t(E)=infinity
SOURCE_QUANTIFIERS: indirect step
SOURCE_CONCLUSION: exists compact K subset E with 0<H^t(K)<infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.dimH#choose-t, ext:besicovitch1952
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.dimH#choose-t | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1709 | supplies t with H^t(E)=infinity and E compact
EDGE: ext:besicovitch1952 | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1708-L1709 | cited theorem applied to E
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.dimH#marstrand
KIND: application
TITLE: Apply Marstrand slicing: line ell with dimH(K cap ell)=t-1>0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-mar@L1713-L1717
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-mar@L1713-L1717
CONTRACT_ID: paper.thmC.dimH.marstrand
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; compact K subset E, 0<H^t(K)<infinity, 1<t<=2
SOURCE_QUANTIFIERS: indirect step
SOURCE_CONCLUSION: exists line ell with dimH(K cap ell)=t-1>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.dimH#besicovitch, ext:marstrand1954
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.dimH#besicovitch | source/arxiv-2607.26878v2-Revision.tex#dimH-mar@L1713-L1713 | supplies K
EDGE: ext:marstrand1954 | source/arxiv-2607.26878v2-Revision.tex#dimH-mar@L1713-L1714 | cited slicing theorem applied to K
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.dimH#contradiction
KIND: step
TITLE: K cap ell has at most three points, so dimension 0, contradicting t-1>0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-contra@L1718-L1719
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH-contra@L1718-L1719
CONTRACT_ID: paper.thmC.dimH.contradiction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: indirect step
SOURCE_CONCLUSION: contradiction hence dimH E<=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.dimH#marstrand, prop:Econstraints.C1
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.dimH#marstrand | source/arxiv-2607.26878v2-Revision.tex#dimH-contra@L1718-L1718 | slice has dimension t-1>0
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#dimH-contra@L1718-L1718 | E cap ell has at most three points so K cap ell is finite of dimension 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.dimH
KIND: theorem
TITLE: Theorem C(3): dimH E(g,Lambda_3)<=1 (relative to Besicovitch and Marstrand)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L338-L345
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#dimH@L1703-L1719
CONTRACT_ID: paper.thmC.dimH
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; (frozen form, ruling S-3) hBes: Besicovitch subset theorem and hMar: Marstrand slicing theorem as explicit hypotheses
SOURCE_QUANTIFIERS: for all hBes,hMar,g,Lambda_3
SOURCE_CONCLUSION: dimH E(g,Lambda_3)<=1
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCDimH.lean
FROZEN_DECL: HRTSym.thmC_dimH_le_one_of_marstrand
FROZEN_ANCHOR_ID: ThmCDimH_v1
FROZEN_ABI_SHA256: 993a36ae1a3b28d9cefa6a939a2fc9076a47a2931d8c7895a5942bc02205523d
DEPS: review:extensions.dimH#contradiction
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.dimH#contradiction | source/arxiv-2607.26878v2-Revision.tex#dimH@L1718-L1719 | contradiction closes the indirect argument
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source paper states the theorem unconditionally and cites the two classical theorems; the frozen anchor is conditional (S-3). Leaf externals ext:besicovitch1952 and ext:marstrand1954 are consumed by the application steps.

NODE: review:extensions.totally-disconnected#compact-connected
KIND: step
TITLE: Reduce to a compact connected C subset E with more than one point (closure)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-C@L1722-L1724
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-C@L1722-L1724
CONTRACT_ID: paper.thmC.td.C
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; connected subset of E with more than one point (indirect)
SOURCE_QUANTIFIERS: indirect
SOURCE_CONCLUSION: exists compact connected C subset E with >1 point
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.i
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#td-C@L1723-L1724 | closure stays in E since E is closed, and is compact
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Closure of connected is connected; compact as closed subset of compact E.

NODE: review:extensions.totally-disconnected#projection
KIND: step
TITLE: p(C)=[alpha,beta] with alpha<beta (else C inside a vertical line, singleton by C1)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-proj@L1724-L1727
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-proj@L1724-L1727
CONTRACT_ID: paper.thmC.td.projection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; C compact connected subset of E with >1 point; p(x,y)=x
SOURCE_QUANTIFIERS: indirect
SOURCE_CONCLUSION: p(C)=[alpha,beta] with alpha<beta
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.totally-disconnected#compact-connected, prop:Econstraints.C1
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#compact-connected | source/arxiv-2607.26878v2-Revision.tex#td-proj@L1724-L1725 | continuous image of compact connected set is a compact interval
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#td-proj@L1725-L1727 | a degenerate projection puts C on a vertical line, hence at most three points; connected finite set is a singleton
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.totally-disconnected#graph
KIND: step
TITLE: Choose J avoiding the multi-point fibre; p restricted to C_J is a homeomorphism onto J, so C_J is a continuous graph
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-graph@L1729-L1742
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-graph@L1729-L1742
CONTRACT_ID: paper.thmC.td.graph
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; p(C)=[alpha,beta] (indirect)
SOURCE_QUANTIFIERS: indirect
SOURCE_CONCLUSION: exists J=[s,t] subset (alpha,beta) nondegenerate and continuous f:J->R with C_J={(x,f(x)):x in J}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.totally-disconnected#projection, prop:Econstraints.C2, prop:Econstraints.C1
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#projection | source/arxiv-2607.26878v2-Revision.tex#td-graph@L1731-L1738 | surjectivity of p onto J inside p(C)
EDGE: prop:Econstraints.C2 | source/arxiv-2607.26878v2-Revision.tex#td-graph@L1729-L1731 | at most one vertical fibre has two or more points; J avoids its abscissa
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#td-graph@L1737-L1738 | fibres over J are single points (needs fibre cardinality control)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Textbook: compact to Hausdorff continuous bijection is a homeomorphism. Fibre uniqueness over J comes from C2 (vertical direction) with fibres over J nonempty by surjectivity.

NODE: review:extensions.totally-disconnected#chord-ivt
KIND: step
TITLE: Chord slope m, h(x)=f(x)-mx, nonconstant by C1, IVT gives x1<u<x2 with h=c
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-ivt@L1744-L1754
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-ivt@L1744-L1754
CONTRACT_ID: paper.thmC.td.chordIVT
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; graph C_J of continuous f over J=[s,t]
SOURCE_QUANTIFIERS: indirect
SOURCE_CONCLUSION: h(s)=h(t); exists u, c strictly between h(s),h(u), and x1 in (s,u), x2 in (u,t) with h(x1)=h(x2)=c
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.totally-disconnected#graph, prop:Econstraints.C1
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#graph | source/arxiv-2607.26878v2-Revision.tex#td-ivt@L1744-L1754 | works with the continuous function f whose graph lies in E
EDGE: prop:Econstraints.C1 | source/arxiv-2607.26878v2-Revision.tex#td-ivt@L1749-L1750 | if h were constant the infinite graph would lie on one line meeting E in at most three points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: IVT textbook.

NODE: review:extensions.totally-disconnected#parallel-chords
KIND: step
TITLE: Two distinct parallel lines each contain two points of E, contradicting C2 (fig:chords)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-chords@L1754-L1762
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td-chords@L1754-L1762
CONTRACT_ID: paper.thmC.td.chords
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points; x1,x2,s,t as above
SOURCE_QUANTIFIERS: indirect
SOURCE_CONCLUSION: contradiction hence E totally disconnected
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.totally-disconnected#chord-ivt, prop:Econstraints.C2
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#chord-ivt | source/arxiv-2607.26878v2-Revision.tex#td-chords@L1754-L1760 | supplies the two chords: points at s,t on y=mx+h(s), points at x1,x2 on y=mx+c, c different from h(s)
EDGE: prop:Econstraints.C2 | source/arxiv-2607.26878v2-Revision.tex#td-chords@L1760-L1761 | two distinct lines of slope m each contain two points of E
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure fig:chords (L1791-L1831) illustrates this step.

NODE: review:extensions.totally-disconnected
KIND: theorem
TITLE: Theorem C(4): E(g,Lambda_3) is totally disconnected
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L338-L345
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#td@L1721-L1762
CONTRACT_ID: paper.thmC.totallyDisconnected
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: for all g, Lambda_3
SOURCE_CONCLUSION: every connected subset of E has at most one point
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCTotallyDisconnected.lean
FROZEN_DECL: HRTSym.thmC_totallyDisconnected
FROZEN_ANCHOR_ID: ThmCTotallyDisconnected_v1
FROZEN_ABI_SHA256: 8d08cf005a19f72242668979d9ab274a2176f3e94e7e7015c45ccb092f00ff80
DEPS: review:extensions.totally-disconnected#parallel-chords
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#parallel-chords | source/arxiv-2607.26878v2-Revision.tex#td@L1761-L1762 | the contradiction concludes
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: review:extensions.ae-independent#gram-closed
KIND: step
TITLE: D_g={det G_g(mu)=0} is closed (hence Borel) in (R^2)^4
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-gram@L1765-L1773
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-gram@L1765-L1773
CONTRACT_ID: paper.thmC.ae.gramClosed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; mu=(mu_1..mu_4) in (R^2)^4
SOURCE_QUANTIFIERS: g
SOURCE_CONCLUSION: D_g closed; D_g records linear dependence of pi(mu_j)g
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5#tfshift-continuous
ROUTES: -
ROUTE_FOR: -
EDGE: sec5#tfshift-continuous | source/arxiv-2607.26878v2-Revision.tex#ae-gram@L1772-L1773 | Gram entries and determinant are continuous in mu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Textbook: det of Gram matrix vanishes iff the vectors are linearly dependent; used again at the final conclusion.

NODE: review:extensions.ae-independent#repeated-null
KIND: step
TITLE: Triples in R^6 with repeated entries form a Lebesgue-null set
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-rep@L1774-L1775
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-rep@L1774-L1775
CONTRACT_ID: paper.thmC.ae.repeatedNull
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mu'=(mu_1,mu_2,mu_3) in (R^2)^3=R^6
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: set of triples with a repeated entry is null in R^6
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): asserted; finite union of proper linear subspaces.

NODE: review:extensions.ae-independent#fibre-identity
KIND: step
TITLE: For non-repeated mu', the fibre (D_g)_{mu'} equals E(g,{mu_1,mu_2,mu_3})
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-fibre@L1775-L1781
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-fibre@L1775-L1781
CONTRACT_ID: paper.thmC.ae.fibre
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mu_1,mu_2,mu_3 distinct; g nonzero
SOURCE_QUANTIFIERS: mu'
SOURCE_CONCLUSION: {mu_4: det G_g(mu',mu_4)=0}=E(g,{mu_1,mu_2,mu_3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5#three-points-independent, def:E, def:E#fourth-points
ROUTES: -
ROUTE_FOR: -
EDGE: sec5#three-points-independent | source/arxiv-2607.26878v2-Revision.tex#ae-fibre@L1775-L1777 | first three vectors independent so dependence of four means the fourth lies in their span
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#ae-fibre@L1778-L1781 | identifies the fibre with E via membership pi(mu_4)g in V
EDGE: def:E#fourth-points | source/arxiv-2607.26878v2-Revision.tex#ae-fibre@L1778-L1781 | fourth points producing dependence are exactly the points of E
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses Gram determinant zero iff dependent (textbook).

NODE: review:extensions.ae-independent#tonelli
KIND: step
TITLE: Tonelli on R^6 x R^2: volume(D_g)=integral of volume of fibres = 0 (eq:TonelliD)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1788
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1788
CONTRACT_ID: paper.thmC.ae.tonelli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g nonzero
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: volume(D_g)=0 in (R^2)^4
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.ae-independent#gram-closed, review:extensions.ae-independent#repeated-null, review:extensions.ae-independent#fibre-identity, review:extensions.null#tonelli
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.ae-independent#gram-closed | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1783 | measurability of D_g for Tonelli
EDGE: review:extensions.ae-independent#repeated-null | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1774-L1786 | null set of triples contributes nothing to the integral
EDGE: review:extensions.ae-independent#fibre-identity | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1786 | fibres are E-sets for non-repeated triples
EDGE: review:extensions.null#tonelli | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1783 | fibres have measure zero by the first part of the proof
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen statement uses Measure.pi on Fin 4 -> R x R; identification with R^6 x R^2 product is routine carrier change.

NODE: review:extensions.ae-independent
KIND: theorem
TITLE: Theorem C(5): G(g,Lambda) independent for a.e. ordered four-point configuration
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L342-L344
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae@L1764-L1788
CONTRACT_ID: paper.thmC.aeIndependent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero
SOURCE_QUANTIFIERS: for all g; a.e. mu in (R^2)^4
SOURCE_CONCLUSION: G(g,{mu_1..mu_4}) linearly independent for Lebesgue-a.e. mu; exceptional set depends on g
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCAeLinearIndependent.lean
FROZEN_DECL: HRTSym.thmC_ae_linearIndependent
FROZEN_ANCHOR_ID: ThmCAeLinearIndependent_v1
FROZEN_ABI_SHA256: 8e571c10d011cda0a63f1e984967d90145a676a6b431311b9bfbfab6383d0bc5
DEPS: review:extensions.ae-independent#tonelli
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.ae-independent#tonelli | source/arxiv-2607.26878v2-Revision.tex#ae@L1782-L1788 | volume of D_g zero; complement is independent configurations via Gram criterion
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Final step uses Gram determinant nonzero iff independent (textbook).

NODE: sec1#counterexample-configs#translation
KIND: step
TITLE: Translating a configuration preserves independence with the same window
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-trans@L320-L321
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-trans@L320-L321
CONTRACT_ID: paper.cor.cex.translation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R); finite configuration Lambda; nu in R^2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: G(g,Lambda-nu) independent iff G(g,Lambda) independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.iii#cocycle
ROUTES: -
ROUTE_FOR: -
EDGE: prop:Ebasic.iii#cocycle | source/arxiv-2607.26878v2-Revision.tex#cex-trans@L320-L321 | pi(lambda) is a unimodular multiple of pi(nu)pi(lambda-nu), and pi(nu) is unitary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source states it as a one-line fact; cocycle relation from Prop 5.2 proof. SOURCE_GAP (minor): not proved at the site.

NODE: sec1#counterexample-configs#dilation-covariance
KIND: step
TITLE: Unitary dilation U with U pi(a,b) U^-1 proportional to pi(a/2,2b)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-dil@L314-L322
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-dil@L321-L322
CONTRACT_ID: paper.cor.cex.dilationCovariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D(x,y)=(x/2,2y); g in L2(R)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: exists unitary U on L2(R) and unimodular scalars with U pi(lambda) U^-1 = c pi(D lambda); independence of G(g,Lambda) iff of G(Ug,D Lambda)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#tfshift
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#tfshift | source/arxiv-2607.26878v2-Revision.tex#cex-dil@L321-L322 | covariance computed from pi=M T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the unitary dilation associated with D is invoked without formulas.

NODE: sec1#counterexample-configs#dilation-real
KIND: step
TITLE: The unitary dilation preserves real-valuedness and nonzeroness
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-real@L321-L322
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-real@L321-L322
CONTRACT_ID: paper.cor.cex.dilationReal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) real-valued a.e., nonzero
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Ug real-valued a.e. and nonzero
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#counterexample-configs#dilation-covariance
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#counterexample-configs#dilation-covariance | source/arxiv-2607.26878v2-Revision.tex#cex-real@L321-L322 | U is composition with scaling times a positive constant
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: sec1#counterexample-configs#image
KIND: step
TITLE: D(Lambda_{alpha,beta}-(alpha,beta/2))={(0,0),(0,1),(1/2,0),(-alpha/2,-beta)} and Corollary B hypotheses (s=1/2, a=-alpha/2, b=-beta, abs≠0, four distinct points)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-image@L307-L319
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-image@L314-L319
CONTRACT_ID: paper.cor.cex.image
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha,beta real, alpha≠0, beta≠0 (ruling D-2: not printed in source)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: image configuration has form of Corollary B with s=1/2, a=-alpha/2, b=-beta, four distinct points, a b s nonzero
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure arithmetic. SOURCE_GAP: the hypotheses alpha≠0, beta≠0 needed for distinctness and a b s≠0 are not printed (ruling D-2).

NODE: sec1#counterexample-configs
KIND: corollary
TITLE: Counterexample configurations Lambda_{alpha,beta} admit no dependence with nonzero real-valued windows
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex@L307-L325
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex@L314-L325
CONTRACT_ID: paper.cor.counterexampleConfig
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha,beta real with alpha≠0, beta≠0 (ruling D-2); g nonzero real-valued in L2(R)
SOURCE_QUANTIFIERS: alpha,beta,g
SOURCE_CONCLUSION: G(g,{(0,0),(alpha,beta/2),(alpha+1,beta/2),(alpha,(beta+1)/2)}) is linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/CorCounterexampleConfig.lean
FROZEN_DECL: HRTSym.corCounterexampleConfig
FROZEN_ANCHOR_ID: CorCounterexampleConfig_v1
FROZEN_ABI_SHA256: 477709d2327098b465863de0aa9b5b94761becb6690440b07182b7644f1a0beb
DEPS: sec1#counterexample-configs#image, sec1#counterexample-configs#translation, sec1#counterexample-configs#dilation-covariance, sec1#counterexample-configs#dilation-real, review:real
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#counterexample-configs#image | source/arxiv-2607.26878v2-Revision.tex#cex@L316-L319 | computes the transformed configuration and checks Corollary B hypotheses
EDGE: sec1#counterexample-configs#translation | source/arxiv-2607.26878v2-Revision.tex#cex@L314-L314 | first transformation: subtract (alpha,beta/2)
EDGE: sec1#counterexample-configs#dilation-covariance | source/arxiv-2607.26878v2-Revision.tex#cex@L314-L322 | second transformation: dilation D
EDGE: sec1#counterexample-configs#dilation-real | source/arxiv-2607.26878v2-Revision.tex#cex@L321-L322 | window Ug remains real-valued so Corollary B applies
EDGE: review:real | source/arxiv-2607.26878v2-Revision.tex#cex@L322-L324 | Corollary B applied to the transformed configuration and window
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owned by slice C; review:real is owned by slice B. Statement is not printed as a labeled result; the Lean frozen anchor records it as Cor (ruling D-2).


## 2. Coverage items

ITEM: C.def-TaMb
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-defs@L175-L177
DISPOSITION: NODE sec1#tfshift
REASON: definition of T_a, M_b
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.def-gabor-system
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-gabor@L178-L181
DISPOSITION: NODE sec1#tfshift
REASON: Gabor system is the set of tfShift images; independence convention is carried by each frozen statement
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.hist-conjecture
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-history@L183-L193
DISPOSITION: EXCLUDED
REASON: historical background on HRT conjecture and counterexamples; not in the closure of any frozen root; cited works faulhuber2026, oussa2026fourpoint, dai2026minimum, jasper2026 are not consumed by any proof
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-heil1996-conj
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-history@L183-L184
DISPOSITION: EXCLUDED
REASON: conjecture attribution only; the consumed result (collinear independence) is the node ext:heil1996 via the section-5 use sites
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.oussa-program
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-oussa@L195-L210
DISPOSITION: EXCLUDED
REASON: survey of Oussa program and open cases; no proof consumes it
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.classical-positive
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-classical@L213-L224
DISPOSITION: EXCLUDED
REASON: classical positive results survey; the results actually used are modeled at their use sites (ext:heil1996, ext:linnell1999, ext:demeter2012 at L1598,L1667-L1668); liu2019, Groc2001, heil2006, heil2015 not consumed
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.overview
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-overview@L226-L232
DISPOSITION: EXCLUDED
REASON: prose overview of the three results
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.thmA-statement
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-two-lines@L235-L243
DISPOSITION: NODE review:two-lines
REASON: Theorem A statement; node owned by slice B
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.commensurable-remark
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-commens@L246-L252
DISPOSITION: EXCLUDED
REASON: reduction remark (translations and metaplectic changes of coordinates) justifying that Theorem A covers all parallel pairs; Theorem A is stated in normalized form and no frozen root consumes the reduction; cf. ext:groc2001.metaplectic (cross-slice)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.symmetric-family
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-symm@L254-L268
DISPOSITION: EXCLUDED
REASON: symmetric family Lambda_n and shear S_z: normalization remark, not consumed by a frozen root; comparison with okoudjou2019 Theorem 6 is commentary (ext:okoudjou2019.thm6 cross-slice)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.proof-idea-thmA
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-idea-A@L270-L284
DISPOSITION: EXCLUDED
REASON: informal proof sketch of Theorem A; the actual proof is in other slices (sec4, sec2) and nodes there
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.restriction-principle
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-restr@L286-L288
DISPOSITION: EXCLUDED
REASON: pointer to okoudjou2019extension restriction principle; used in the proof of Corollary B (slice B)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.corB-statement
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-real@L289-L296
DISPOSITION: NODE review:real
REASON: Corollary B statement; node owned by slice B
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.corB-sketch
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-corB-sketch@L298-L305
DISPOSITION: EXCLUDED
REASON: informal sketch; the proof of Corollary B is at L1150-L1202 (review:real, slice B); the remark that metaplectic normalization need not preserve real-valuedness is commentary
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cex-def-display
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-def@L307-L313
DISPOSITION: NODE sec1#counterexample-configs
REASON: definition of Lambda_{alpha,beta} display is the configuration in the frozen statement; citations oussa2026fourpoint, dai2026minimum are background only
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cex-image-display
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-image@L314-L319
DISPOSITION: NODE sec1#counterexample-configs#image, sec1#counterexample-configs
REASON: computed image under translation and dilation D
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cex-argument
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-arg@L320-L325
DISPOSITION: NODE sec1#counterexample-configs#translation, sec1#counterexample-configs#dilation-covariance, sec1#counterexample-configs#dilation-real, sec1#counterexample-configs
REASON: translation invariance, dilation real-valuedness, application of Corollary B
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.setup-E
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-setup-E@L327-L336
DISPOSITION: NODE def:E, sec1#tfshift, sec5#three-points-independent
REASON: setup for Theorem C: V, E, pi, dimension of V; intro citation of extension principle okoudjou2019extension is context
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.thmC-statement
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-extensions@L338-L345
DISPOSITION: NODE review:extensions.compact, review:extensions.null, review:extensions.dimH, review:extensions.totally-disconnected, review:extensions.ae-independent
REASON: Theorem C split into five independent anchors (ruling S-2)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.thmC-sketch
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-idea-C@L347-L354
DISPOSITION: EXCLUDED
REASON: informal sketch duplicating the Section 5 proof, which is fully modeled by nodes
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.outline
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-outline@L356-L361
DISPOSITION: EXCLUDED
REASON: paper outline
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.sec5-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec5-intro@L1590-L1602
DISPOSITION: NODE sec5#three-points-independent, sec1#tfshift
REASON: setup, pi notation, three-point independence giving dim V=3; citations heil1996, linnell1999 are cross-slice ext nodes
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.def-E
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#def-E@L1604-L1613
DISPOSITION: NODE def:E, def:E#fourth-points
REASON: definition and its characterization of fourth points
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.level-set-remark
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#E-remark@L1615-L1618
DISPOSITION: EXCLUDED
REASON: remark relating E to extension function and counterexamples; commentary not consumed
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.prop-Ebasic
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1620-L1633
DISPOSITION: NODE prop:Ebasic, prop:Ebasic.i, prop:Ebasic.ii, prop:Ebasic.iii
REASON: statement of Proposition 5.2
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.Ebasic-proof-i
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-i@L1636-L1638
DISPOSITION: NODE prop:Ebasic.i#closed, prop:Ebasic.i#bounded, sec5#tfshift-continuous, ext:okoudjou2019.cor2
REASON: closedness via continuity; boundedness by cited Corollary 2
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.Ebasic-proof-ii
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-ii@L1639-L1640
DISPOSITION: NODE prop:Ebasic.ii
REASON: vectors lie in three-dimensional V
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.Ebasic-proof-iii
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-iii@L1642-L1648
DISPOSITION: NODE prop:Ebasic.iii#cocycle, prop:Ebasic.iii#span, prop:Ebasic.iii
REASON: cocycle, span identity, set identity
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.remark-after-Ebasic
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-remark@L1651-L1654
DISPOSITION: EXCLUDED
REASON: transition sentence to Proposition 5.3; content is modeled in prop:Econstraints
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.prop-Econstraints
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1656-L1663
DISPOSITION: NODE prop:Econstraints, prop:Econstraints.C1, prop:Econstraints.C2
REASON: statement of Proposition 5.4 (constraints C1, C2)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.Econstraints-proof
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1665-L1671
DISPOSITION: NODE prop:Econstraints.C1, prop:Econstraints.C2, ext:heil1996, ext:demeter2012
REASON: collinear and (2,2) independence contradict Ebasic(ii)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.thmC-commented
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC-commented@L1677-L1685
DISPOSITION: EXCLUDED
REASON: TeX-commented-out theorem Estructure; not part of the compiled paper
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.proof-null
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-null@L1693-L1701
DISPOSITION: NODE review:extensions.null#fibre-bound, review:extensions.null#tonelli, review:extensions.null
REASON: measure zero via C1 and Tonelli
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.proof-dimH
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH@L1703-L1719
DISPOSITION: NODE review:extensions.dimH#choose-t, review:extensions.dimH#besicovitch, review:extensions.dimH#marstrand, review:extensions.dimH#contradiction, review:extensions.dimH, ext:besicovitch1952, ext:marstrand1954
REASON: Hausdorff dimension argument; Besicovitch (L1708) and Marstrand (L1713) citations
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-besicovitch
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH-bes@L1708-L1709
DISPOSITION: NODE ext:besicovitch1952
REASON: cited external theorem
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-marstrand
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH-mar@L1713-L1714
DISPOSITION: NODE ext:marstrand1954
REASON: cited external theorem
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.proof-td
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-td@L1721-L1762
DISPOSITION: NODE review:extensions.totally-disconnected#compact-connected, review:extensions.totally-disconnected#projection, review:extensions.totally-disconnected#graph, review:extensions.totally-disconnected#chord-ivt, review:extensions.totally-disconnected#parallel-chords, review:extensions.totally-disconnected
REASON: total disconnectedness argument: closure, projection, homeomorphism onto graph, chord IVT, parallel-line contradiction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.proof-ae
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-ae@L1764-L1788
DISPOSITION: NODE review:extensions.ae-independent#gram-closed, review:extensions.ae-independent#repeated-null, review:extensions.ae-independent#fibre-identity, review:extensions.ae-independent#tonelli, review:extensions.ae-independent
REASON: a.e. independence via Gram determinant set and Tonelli
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.display-G-D
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-GD@L1765-L1771
DISPOSITION: NODE review:extensions.ae-independent#gram-closed
REASON: definition of G_g and D_g
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.eq-TonelliD
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq-TonelliD@L1784-L1787
DISPOSITION: NODE review:extensions.ae-independent#tonelli
REASON: displayed Tonelli identity eq:TonelliD
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.fig-chords
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#fig-chords@L1791-L1831
DISPOSITION: NODE review:extensions.totally-disconnected#parallel-chords
REASON: figure illustrating the chord contradiction; also tikz code lines
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-okoudjou-cor2
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-okoudjou-cor2@L1637-L1638
DISPOSITION: NODE ext:okoudjou2019.cor2
REASON: Corollary 2 of okoudjou2019extension used for boundedness
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-heil-linnell-3pt
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-3pt@L1597-L1598
DISPOSITION: NODE ext:heil1996, ext:linnell1999
REASON: three-point HRT
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-heil-collinear
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-collinear@L1666-L1667
DISPOSITION: NODE ext:heil1996
REASON: collinear independence
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-demeter2012
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-dz@L1667-L1668
DISPOSITION: NODE ext:demeter2012
REASON: (2,2) independence
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-okoudjou-principle
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-ext-principle@L1592-L1592
DISPOSITION: EXCLUDED
REASON: extension principle attribution, context
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.cite-oussa-dai-sec5
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-cex-sec5@L1617-L1618
DISPOSITION: EXCLUDED
REASON: counterexample citations in remark; background only
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.sec5-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec5-heading@L1590-L1590
DISPOSITION: EXCLUDED
REASON: section heading (Section 5)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -

ITEM: C.intro-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-heading@L174-L174
DISPOSITION: EXCLUDED
REASON: section heading (Introduction)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-C
REVIEWER: -


## 3. Ambiguities, cross-slice references, suspected source gaps

Cross-slice references (not defined here): review:two-lines (ThmA anchor, referenced only in coverage C.thmA-statement), review:real (Corollary B anchor; consumed by sec1#counterexample-configs), ext:heil1996, ext:linnell1999, ext:demeter2012, ext:okoudjou2019.cor2 (consumed in section 5; defined by other slices per canonical IDs). Other canonical IDs mentioned but not consumed: ext:okoudjou2019.thm6, ext:groc2001.metaplectic.
Note: the theorem label review:extensions is not a node; the five anchors review:extensions.* are the roots, independent per S-2 (no anchor depends on another anchor; each routes through prop:Ebasic.*, prop:Econstraints.*, or its own step nodes).
Note: sec5#three-points-independent is modeled with edges to ext:heil1996 and ext:linnell1999 jointly (source cites both at L1598); if slice owners define ext:heil1996 as collinear only, this edge is appropriately partial.
Suspected source gaps (marked SOURCE_GAP in notes): continuity of lambda->pi(lambda)g (sec5#tfshift-continuous); unimodular cocycle (prop:Ebasic.iii#cocycle); def:E#fourth-points needs three-point independence; unitary dilation formulas for D (cex step); alpha,beta nonzero not printed in the Lambda_{alpha,beta} paragraph (ruling D-2); t<=2 not stated before Marstrand; repeated-triples null set asserted; Cor 2 of okoudjou2019 applied without hypothesis check (e.g. normalization); stated Marstrand without restriction t<=2.
Modeling note: Ebasic(iii) is not consumed by any later proof in the source; included for coverage (the counterexample step reuses the cocycle fact at L320-L321 but the source does not cite it).
Modeling note: The edge sec1#counterexample-configs#translation -> prop:Ebasic.iii#cocycle is an extractor judgement (source gives no justification at L320); reviewer may drop or mark SOURCE_GAP.
Modeling note: ordered-carrier change Measure.pi on Fin 4 -> R x R vs R^6 x R^2 in the a.e. Tonelli step is routine but a plausible Lean obligation.
