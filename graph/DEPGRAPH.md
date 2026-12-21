# Proof dependency database — HRTSymLean (Guan–Okoudjou, HRT symmetric configurations)

GRAPH_VERSION: 4
ROOTS: review:two-lines, thm:32, review:real, sec1#counterexample-configs, review:extensions.compact, review:extensions.null, review:extensions.dimH, review:extensions.totally-disconnected, review:extensions.ae-independent, dz:prop2.1, Sec6, def:E, sec1#tfshift
CORPUS: source/arxiv-2607.26878v2-Revision.tex sha256:01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2; source/demeter-zaharescu-2012-jmaa.extracted.txt sha256:8c8ab6e56f6119ace34da38cf366ca4d58165a1213878921d0503cba593075ec (text of source/demeter-zaharescu-2012-jmaa.pdf sha256:b9d2e295742ad3d86c1728b1c08d05be8740ec9dd4a703bfec6a496174dedb1b)
CONVENTIONS: pi(a,b) = M_b T_a with (a,b) = (time, frequency) (D-1); native L2(R), points in R x R (D-1); linear independence over the Finset subtype; Theorem C split into five independent anchors (S-2); C.3 relative to Besicovitch and Marstrand (S-3, D-3 sup metric); DZ Prop 2.1 formalized for odd k, 0<alpha<1 (S-4); condition (3) with j from 1, Lemma 4.1 over all E, D (D-4); alpha, beta nonzero in the counterexample corollary (D-2); Theorem 3.1 read with Lambda_0 (W-1)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results are EXTERNAL leaf nodes; each must be proved in Lean or bypassed by an author-approved route before a dependent node is credited, except ext:besicovitch1952 and ext:marstrand1954, which enter review:extensions.dimH as frozen hypotheses (S-3); textbook facts used in one line (Tonelli, Egorov, IVT, compact-to-Hausdorff bijection, factorization over C, isolated zeros of analytic functions) are not nodes and are named in the consuming step's NOTE; asserted but unproved bridges are steps marked SOURCE_GAP; externals with no hypothesis slot in a frozen statement (ext:linnell1999, ext:heil1996, ext:demeter2012, ext:okoudjou2019.cor2, ext:okoudjou2019.thm6) must be proved in Lean or bypassed by an author-approved route (project routes R-1..R-7, approved by SG 2026-12-21, docs/approvals/2026-12-21-routes.md) before any dependent anchor is credited
FROZEN_ANCHORS: thm:32, review:real, Sec6, review:two-lines, sec1#tfshift, def:E, review:extensions.compact, review:extensions.null, review:extensions.dimH, review:extensions.totally-disconnected, review:extensions.ae-independent, sec1#counterexample-configs, dz:prop2.1
FROZEN_MANIFEST: manifest/frozen-anchors.json | sha256:b2af31ec69239c031de20d830129a955b0ab8e9372413f8b77b18b5e0de30f98
WRITER: orchestrator-session-01R5qLAr
GLOBAL_REVIEWER: global-review-1
GLOBAL_REVIEW_REF: docs/audits/2026-12-21-graph/global-review-1.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are planning metadata only.

## Nodes

NODE: sec2#normalization
KIND: step
TITLE: Dilation to the normalized configuration Lambda (a,b>0, v=ab)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L370-L398
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L370-L398
CONTRACT_ID: S2.normalization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R); Lambda_0={(0,0),(0,1),(0,-1),(a,b),(a,-b)} with ab != 0; (a,b)=(time,frequency); pi(a,b)=M_b T_a; D_a g(t)=a^(1/2) g(at)
SOURCE_QUANTIFIERS: g, then a,b with ab!=0; WLOG a,b>0 by time reflection and relabeling of symmetric pairs; then dilation D_a
SOURCE_CONCLUSION: WLOG a,b>0; D_a M_beta T_alpha = M_{a beta} T_{alpha/a} D_a, so G(g,Lambda_0) is linearly independent iff G(D_a g,Lambda) is, where Lambda=diag(a^-1,a)Lambda_0={(0,0),(0,a),(0,-a),(1,v),(1,-v)}, v=ab>0; the dilated window is renamed g
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w11_core
LEAN_NOTE: dilation inside the reduction to HRTRelNoSol
NOTE: Routine unitary-conjugation step; modeled because it fixes the carrier/normalization (Lambda vs Lambda_0, g renamed) used by all later sections. Time-reflection WLOG (a,b>0) is asserted in one clause, not computed (reflection sends (a,b) to (-a,-b)). Note after normalization the 0-time frequencies are +-a with a the ORIGINAL time-shift a, and the time shift is 1.

NODE: sec2#relation-derive
KIND: step
TITLE: Linear dependence of G(g,Lambda) yields the two-term recurrence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
CONTRACT_ID: S2.relationDerive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G(g,Lambda) is linearly dependent (contradiction hypothesis of Section 2); Lambda normalized as in sec2#normalization
SOURCE_QUANTIFIERS: existence of c1,c2,c3,d1,d2 in C then a.e. t in R
SOURCE_CONCLUSION: there exist c1,c2,c3,d1,d2 in C (not all zero a priori) with g(t)P(t)=g(t-1)Q(t) for a.e. t, P=c1+c2 e^{2 pi i a t}+c3 e^{-2 pi i a t}, Q=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}
CONSTANT_SCOPE: coefficients independent of t
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408 | the relation is written for the normalized configuration Lambda (time points 0 and 1, frequencies 0,+-a at time 0 and +-v at time 1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w11_ae_of_not_li
LEAN_NOTE: -
NOTE: SOURCE_GAP: the derivation of the relation from a nontrivial dependence (grouping the five atoms by time shift 0 and 1 and rearranging) is stated as "The following relation holds" with no proof. Also the sign/placement of the constant term c1 and the roles of P,Q are not derived.

NODE: sec2#relation-coeffs-nonzero
KIND: application
TITLE: All five coefficients c1,c2,c3,d1,d2 are nonzero
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
CONTRACT_ID: S2.relationNonzero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: relation of sec2#relation-derive holds for the nontrivial dependence (contradiction hypothesis); Lambda normalized as in sec2#normalization
SOURCE_QUANTIFIERS: same c1..d2 as in the relation
SOURCE_CONCLUSION: c1,c2,c3,d1,d2 are all nonzero
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation-derive, ext:demeter2012, ext:heil1996, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation-derive | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408 | the coefficients whose nonvanishing is asserted are those produced by the recurrence
EDGE: ext:demeter2012 | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408 | (2,2) configurations are resolved by DZ; a vanishing coefficient reduces to such a configuration
EDGE: ext:heil1996 | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408 | collinear three-point configurations (equally spaced) are independent
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408 | Linnell covers collinear (1,3) type configurations with integer lattice structure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2: degenerate coefficients are treated directly (relNoSol_degenerate)
NOTE: SOURCE_GAP: the case-by-case reduction (which vanishing coefficient yields which (2,2) or (1,3) collinear equally spaced configuration, and the exact hypotheses of heil1996/linnell1999 used) is a single sentence. Cross-slice: lem:vanish (slice B, L1370) treats vanishing coefficients for the extended polynomial P_n; record only, no edge. SOURCE_GAP (review slice-review-A): the vanishing cases are not all equally spaced collinear: c1=0 or c2=0/c3=0 leaves a general (2,2) set (covered by DZ Thm 1.4 for all (2,2)); d1=0 or d2=0 leaves 3 equally spaced collinear points plus 1 off-line point, a (3,1) set, which is not obviously Heil/Linnell; several coefficients vanishing simultaneously is also unaddressed. The known (2,2)/(1,3) independence results are proof ingredients carried by the ext DEPS, not statement hypotheses.

NODE: sec2#relation
KIND: display
TITLE: Recurrence relation (eq:ch3_relation)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
CONTRACT_ID: S2.relation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G(g,Lambda) linearly dependent; g nonzero in L2(R); Lambda normalized (sec2#normalization)
SOURCE_QUANTIFIERS: exists c1,c2,c3,d1,d2 in C, all nonzero; then for a.e. t in R
SOURCE_CONCLUSION: g(t)P(t)=g(t-1)Q(t) a.e., with P(t)=c1+c2 e^{2 pi i a t}+c3 e^{-2 pi i a t}, Q(t)=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}, all coefficients nonzero
CONSTANT_SCOPE: coefficients c1..d2 depend only on the dependence relation (hence on g,a,v), not on any later parameter N or epsilon
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation-derive, sec2#relation-coeffs-nonzero
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation-derive | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408 | the display is the output of the derivation
EDGE: sec2#relation-coeffs-nonzero | source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408 | the display records nonzero coefficients
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w11_ae_of_not_li
LEAN_NOTE: coefficients only nontrivial, not all nonzero (R-2)
NOTE: Labeled display reused throughout Sections 3-4 (eq:ch4_ab_modulus takes moduli of it; slice B).

NODE: sec2#omega
KIND: step
TITLE: Invariant full-measure set Omega and positive-measure set A
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
CONTRACT_ID: S2.omegaA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: relation g P_*=g(.-1) Q holds off a null set N_0 (P_*=P of sec2#relation, or P_n of eq:ch6_relation); P_*,Q are nonzero exponential polynomials (so have null zero sets); g nonzero in L2(R)
SOURCE_QUANTIFIERS: N_0 enlarged to contain zeros of P and Q; Omega=R minus union over m in Z of (N_0+m); then A
SOURCE_CONCLUSION: Omega has full measure and is Z-invariant; on Omega the recurrence holds and P,Q != 0; g(t)=0 iff g(t-1)=0 on Omega; {t in Omega: g(t)!=0} is Z-invariant; A={t in Omega cap [0,1]: g(t)!=0} has positive measure
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.decaySet_exists
LEAN_NOTE: null-set saturation inside decaySet_exists
NOTE: Standard facts named, not nodes: zeros of a nonzero exponential polynomial are a null set (analytic zeros); countable union of null sets is null. Positivity of |A| uses g!=0 in L2 and Z-invariance (unstated one-line pigeonhole over integer translates). G1 (slice-review-B): contract read for any nonzero exponential polynomials P_*,Q with g P_*=g(.-1)Q a.e. (P_*=P for n=1; P_n in Section 4, L1401-L1405). global-review-1 G-1: contract generic in (P_*,Q); sec2#relation edge dropped. n=1 consumers (subsec3.2, subsec3.3) already list sec2#relation; Section 4 supplies via sec4#good-set -> lem:vanish, eq:ch6_relation.

NODE: sec2#decay-pointwise
KIND: step
TITLE: Tonelli: H_N(t)->0 for a.e. t in A
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-decay-pointwise@L432-L442
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-decay-pointwise@L432-L442
CONTRACT_ID: S2.decayPointwise
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R); A as in sec2#omega; H_N(t)=sup_{n in Z,|n|>=N}|g(t+n)|
SOURCE_QUANTIFIERS: a.e. t in A (after removing a null subset of A)
SOURCE_CONCLUSION: int_0^1 sum_n |g(t+n)|^2 dt = ||g||_2^2 < infty, hence H_N(t)->0 as N->infty for every t in a full-measure subset of A (which is renamed A)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#omega
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#omega | source/arxiv-2607.26878v2-Revision.tex#sec2-decay-pointwise@L432-L442 | works inside the set A of positive measure produced there
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w10_tail_ae
LEAN_NOTE: -
NOTE: Standard: Tonelli gives finiteness of sum_n|g(t+n)|^2 a.e. in [0,1], so terms tend to 0 and the tail sup tends to 0. The null-subset removal keeps |A|>0.

NODE: eq:L2decay
KIND: display
TITLE: Uniform decay on S (eq:L2decay)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L443-L452
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L443-L452
CONTRACT_ID: S2.L2decay
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A positive measure with H_N(t)->0 for every t in A (sec2#decay-pointwise)
SOURCE_QUANTIFIERS: exists measurable S subset A of positive measure such that
SOURCE_CONCLUSION: lim_{N in Z,|N|->infty} sup_{t in S}|g(t+N)| = 0
CONSTANT_SCOPE: S depends only on g (and a,v through the relation), not on N or epsilon
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#decay-pointwise
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#decay-pointwise | source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L443-L452 | Egorov applied to H_N converging pointwise on A of positive finite measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.decaySet_exists
LEAN_NOTE: -
NOTE: Egorov theorem named (not a node). Cross-slice: consumed in subsec3.x and Sec6-based proofs (slice B) and by rem:sequence.

NODE: sec2#good-set
KIND: claim
TITLE: Good set S: S+Z in Omega and nonvanishing of g,P,Q along orbits
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L409-L462
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L409-L462
CONTRACT_ID: S2.goodSet
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g nonzero in L2(R); relation and its nonzero coefficients hold (Omega, A, S as constructed in the section) [P_*=P (n=1) or P_n (Section 4)]
SOURCE_QUANTIFIERS: S subset A subset Omega cap [0,1] measurable of positive measure; then for t in S, n in Z
SOURCE_CONCLUSION: S+Z subset Omega; recurrence holds on S+Z; g(t+n)!=0, P(t+n)!=0, Q(t+n)!=0 for t in S, n in Z; uniform decay eq:L2decay holds on S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#omega, eq:L2decay
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#omega | source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L454-L462 | S+Z subset Omega by Z-invariance of Omega and S subset A subset Omega; nonvanishing of g along orbits from invariance of the nonzero set of g
EDGE: eq:L2decay | source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L454-L462 | the good set S is the Egorov set on which decay is uniform
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.decaySet_exists
LEAN_NOTE: -
NOTE: Packages the facts about Omega, A, S used later as "S as constructed in Section 2" (L850). Both eq:L2decay and sec2#good-set are canonical; slice B may depend on either. G1 (slice-review-B): contract read for any nonzero exponential polynomials P_*,Q with g P_*=g(.-1)Q a.e. (P_*=P for n=1; P_n in Section 4, L1401-L1405).

NODE: sec2#cf-setup
KIND: definition
TITLE: Continued-fraction setup: convergents, E, D, M_k, N(alpha)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L497
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L497
CONTRACT_ID: S2.cfSetup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational (used with alpha=a>0 of Sec. 3); p_k/N_k regular continued fraction convergents of alpha; N_k<=N_{k+1}
SOURCE_QUANTIFIERS: fix alpha; then choose infinite E subset N and D=D(alpha)>0; discard finitely many indices (N_k>100); then k in E and 0<delta<1/100
SOURCE_CONCLUSION: facts p_kN_{k-1}-p_{k-1}N_k=(-1)^{k-1} and |alpha-p_k/N_k|<=1/(N_kN_{k+1}); E infinite and D with N_k/N_{k+1}<=D min_{1<=j<=k}N_j/N_{j+1} for k in E; N_k>100 on E; 1/M_k:=N_k^2|alpha-p_k/N_k|; N(alpha)={N_k:k in E}
CONSTANT_SCOPE: E and D depend only on alpha; fixed once (witness choice) before epsilon, delta, N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, dz:eq2, dz:eq3, prop2.1#reduce-mod-one
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L475-L478 | approximation bound ∣alpha-p_k/N_k∣<=1/(N_kN_{k+1}) is DZ eq (1)
EDGE: dz:eq2 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L474-L476 | determinant identity is DZ eq (2)
EDGE: dz:eq3 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L480-L486 | existence of infinite E and constant D with the ratio condition is DZ eq (3)
EDGE: prop2.1#reduce-mod-one | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L486 | dz:eq1/eq2/eq3 are stated for 0<alpha<1 while P uses them for any irrational a>0 (Fix an irrational alpha); the reduction mod 1 bridges this
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.exists_infinite_E
LEAN_NOTE: denominators are HRTSym.N
NOTE: Source: this is "recalled" from DZ, not reproved. DZ states these for 0<alpha<1; P uses them for alpha=a>0 irrational (denominators N_k are unchanged by integer shift; p_k shifts accordingly). Uses only N_k<=N_{k+1}. The choice of E,D is a nonconstructive witness; "discarding finitely many indices" keeps (3) for the remaining k since the min is over all j<=k. SOURCE_GAP: reduction from irrational alpha>0 to {alpha} in (0,1) is not stated; see prop2.1#reduce-mod-one.

NODE: prop2.1#reduce-mod-one
KIND: step
TITLE: Reduction of the irrational alpha>0 of P to theta={alpha} in (0,1) (convergents, products, separation set)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L468-L507
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L512
CONTRACT_ID: S2.prop21.reduceModOne
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational (alpha>0 arbitrary, as used with alpha=a in Sec. 3); theta={alpha}; p_k/N_k convergents of alpha
SOURCE_QUANTIFIERS: alpha, then theta={alpha}; then k, x
SOURCE_CONCLUSION: alpha and theta have the same convergent denominators N_k (p_k(alpha)=p_k(theta)+N_k floor(alpha)); prod_{n=1}^N|e^{2 pi i x}-e^{2 pi i alpha n}| = prod_{n=1}^N|e^{2 pi i x}-e^{2 pi i theta n}| and <x-n alpha>=<x-n theta>, so condition (3) for E,D and the separation hypothesis are identical for alpha and theta, putting P's setting in the range 0<alpha<1 required by dz:prop2.1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w3_convergent_den_fract
LEAN_NOTE: with par_e_mul_fract, par_distInt_mul_fract
NOTE: SOURCE_GAP: P never states this reduction for the odd case (it appears only implicitly in rem:parity, which sets theta={alpha} at L510). Needed because dz:prop2.1 (frozen) assumes 0<alpha<1 while Sec. 3 applies Prop 2.1 with alpha=a>0 arbitrary irrational (eq:circle-bounds, L666-L684). Proposed by reviewer slice-review-A; consumers: sec2#cf-setup, prop2.1, rem:parity.

NODE: rem:parity#beta-cf
KIND: step
TITLE: Continued fraction of beta=1-theta, theta={alpha}: same denominators, opposite parity
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522
CONTRACT_ID: S2.parity.betaCF
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational; theta={alpha}=[0;a_1,a_2,...]; beta=1-theta
SOURCE_QUANTIFIERS: theta, then beta=1-theta; cases a_1>=2 and a_1=1
SOURCE_CONCLUSION: alpha and theta have the same continued-fraction denominators; beta=[0;1,a_1-1,a_2,...] if a_1>=2 and beta=[0;a_2+1,a_3,...] if a_1=1; hence apart from finitely many initial terms beta has the same denominators with opposite index parity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522 | works with the convergent denominators N_k of alpha and the set E
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.par_den_reflect
LEAN_NOTE: with par_convergent_reflect
NOTE: Classical continued-fraction identity 1-[0;a_1,a_2,...] (stated, not proved). The passage alpha->theta={alpha} is asserted in one sentence; it is also needed (silently) to say that the product and separation hypotheses depend on alpha only mod 1.

NODE: rem:parity#index-shift
KIND: step
TITLE: Transfer of the E-condition (3) to beta after index shift and larger D
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528
CONTRACT_ID: S2.parity.indexShift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta from rem:parity#beta-cf; E,D from sec2#cf-setup
SOURCE_QUANTIFIERS: k in E; corresponding index k of beta (shifted by +-1); then D increased
SOURCE_CONCLUSION: successive denominator ratios agree after the index shift; so condition N_k/N_{k+1}<=D min_j N_j/N_{j+1} holds at the corresponding indices of beta with D replaced by a larger constant D (depending on alpha); so beta admits an infinite set E of indices of the opposite parity to which dz:prop2.1 applies
CONSTANT_SCOPE: D depends only on alpha; fixed before delta,N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:parity#beta-cf, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: rem:parity#beta-cf | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528 | the index shift and denominator identification come from the continued fraction of beta
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L522-L528 | the condition being transferred is the defining condition of E
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.par_even_unit
LEAN_NOTE: transfer of the E-condition is proved inline; uses par_ratio_pos, par_den_reflect_up/down
NOTE: SOURCE_GAP: Brief assertion: the min over j<=k now includes at most a bounded number of extra/missing initial ratios (1 or two inserted terms), so D only changes by a bounded factor; this detail is not spelled out. Treated as a step because it is the E-membership hypothesis needed to invoke dz:prop2.1 for beta (witness choice of larger D). (review slice-review-A: the claim that successive denominator ratios agree after the index shift and that the defining condition of E remains valid after increasing D, L519-L528, is an asserted bridge; shift +1 adds the ratio 1/a1 to the min, shift -1 drops the j=1 ratio; both fine by hand.)

NODE: rem:parity#conjugation
KIND: step
TITLE: Conjugation identity: product for (alpha,x) equals product for (beta,y), y={-x}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538
CONTRACT_ID: S2.parity.conjugation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta=1-{alpha}; x in [0,1]; y={-x}; N>=1
SOURCE_QUANTIFIERS: x, then y={-x}
SOURCE_CONCLUSION: prod_{n=1}^N |e^{2 pi i x}-e^{2 pi i alpha n}| = prod_{n=1}^N |e^{2 pi i y}-e^{2 pi i beta n}|
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.par_reflection_product
LEAN_NOTE: -
NOTE: Complex conjugation: |z-w|=|conj z - conj w|, e^{-2 pi i x}=e^{2 pi i y}. (review slice-review-A: rem:parity#beta-cf not consumed; only beta=1-{alpha} restated in hypotheses is used.)

NODE: rem:parity#grid
KIND: step
TITLE: Separation hypothesis is preserved under x->y={-x}, alpha->beta
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545
CONTRACT_ID: S2.parity.grid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in [0,1] satisfying min{<x>/N,<x-n alpha>,<x-n/N>:1<=n<=N}>=delta/N; y={-x}, beta=1-{alpha}
SOURCE_QUANTIFIERS: n from 1 to N
SOURCE_CONCLUSION: <y>=<x>; <y-n beta>=<x-n alpha>; reflection permutes the grid {n/N:1<=n<=N} mod 1; hence y satisfies the separation hypothesis (4) for (beta,N,delta)
CONSTANT_SCOPE: delta, N unchanged
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.par_reflection_separation
LEAN_NOTE: -
NOTE: Routine but explicitly stated and needed to apply the odd-index estimate to y. (review slice-review-A: rem:parity#beta-cf not consumed; only beta=1-{alpha} restated in hypotheses is used.)

NODE: rem:parity
KIND: claim
TITLE: Prop 2.1 holds also for even indices (parity transfer)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
CONTRACT_ID: S2.parity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational; E,D as in sec2#cf-setup; k in E even; N=N_k>100; 0<delta<1/100; x in [0,1] with min{<x>/N,<x-n alpha>,<x-n/N>:1<=n<=N}>=delta/N
SOURCE_QUANTIFIERS: alpha, E, D, delta; exists constants c1,c2>0; for all even k in E with N=N_k>100; for all x in [0,1] satisfying the separation hypothesis
SOURCE_CONCLUSION: prod_{n=1}^N |e^{2 pi i x}-e^{2 pi i alpha n}| ~_delta 1 with constants independent of N
CONSTANT_SCOPE: constants depend only on delta (and alpha, D), not on N,k,x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1, rem:parity#beta-cf, rem:parity#index-shift, rem:parity#conjugation, rem:parity#grid, prop2.1#reduce-mod-one
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1 | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L544-L546 | the odd-index estimate is applied to beta and y
EDGE: rem:parity#beta-cf | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522 | beta has the denominators of alpha with opposite parity so even k becomes odd
EDGE: rem:parity#index-shift | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528 | E-condition transfers so the odd-index proposition applies at the shifted index
EDGE: rem:parity#conjugation | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538 | reduces the product for alpha to that for beta
EDGE: rem:parity#grid | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545 | separation hypothesis for y holds
EDGE: prop2.1#reduce-mod-one | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L510-L512 | theta={alpha} in (0,1) is the setting of the frozen anchor; the conjugation identity starts from alpha itself
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dzAll_of_dz
LEAN_NOTE: -
NOTE: Anchor-consumption: dz:prop2.1 is the frozen DZ statement for odd k and 0<alpha<1. The remark never states its own conclusion explicitly; statement fields are reconstructed from "Applying the odd-index estimate to beta proves the required estimate for even indices".

NODE: prop2.1
KIND: proposition
TITLE: P Proposition 2.1 (product estimate; cited from DZ, all indices k in E)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L505
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
CONTRACT_ID: S2.prop21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational with E,D as in sec2#cf-setup; k in E; N=N_k>100; p=p_k; M=M_k; 0<delta<1/100; x in [0,1] with min{<x>/N,<x-n alpha>,<x-n/N>:1<=n<=N}>=delta/N
SOURCE_QUANTIFIERS: alpha, E, D, delta; exists c1,c2>0; for all k in E with N_k>100; for all x in [0,1] satisfying the separation hypothesis
SOURCE_CONCLUSION: prod_{n=1}^N |e^{2 pi i x}-e^{2 pi i alpha n}| ~_delta 1 (two-sided bound with constants depending on delta, alpha, D but not on N,k,x)
CONSTANT_SCOPE: implicit constants depend on delta and the fixed data of alpha (E,D) only; independent of N (DZ Remark 2.2)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1, rem:parity, sec2#cf-setup, prop2.1#reduce-mod-one
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1 | source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507 | DZ Proposition 2.1 gives the odd-index case
EDGE: rem:parity | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547 | P states the proposition for all k in E; even indices are obtained via the parity remark
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507 | N_k,p_k,M_k,E,D are those of the continued-fraction setup
EDGE: prop2.1#reduce-mod-one | source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L505 | use of dz:prop2.1 for alpha>1 requires the reduction to {alpha}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dzAll_of_dz
LEAN_NOTE: -
NOTE: P cites DZ Prop 2.1 but states it without oddness; the even case is justified only by rem:parity. DZ states it for 0<alpha<1; P applies it with alpha=a>0 (reduction mod 1 implicit). SOURCE_GAP: odd case needs alpha in (0,1); P applies it to arbitrary irrational alpha>0 with no reduction. The odd/even split (dz:prop2.1 for odd k, rem:parity for even k) is a legitimate conjunction: both cases are needed to cover all k in E.

NODE: Sec3#factorization
KIND: step
TITLE: Factorization of P into two linear factors in e^{2 pi i a t}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L589-L600
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L589-L600
CONTRACT_ID: S2.Sec3.factorization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P(t)=c1+c2 e^{2 pi i a t}+c3 e^{-2 pi i a t} with c2,c3 nonzero; a real; omega=e^{2 pi i a t}
SOURCE_QUANTIFIERS: rho_1,rho_2 roots of c2 w^2+c1 w+c3=0; then t_0,t_1 in R, N>=1
SOURCE_CONCLUSION: e^{2 pi i a t}P(t)=c2(e^{2 pi i a t}-rho_1)(e^{2 pi i a t}-rho_2), rho_1rho_2=c3/c2, rho_1+rho_2=-c1/c2; hence prod_{n=-N}^{-1}|P(t_1+n)|/prod_{n=1}^N|P(t_0+n)| = prod_{j=1,2} prod_{n=-N}^{-1}|e^{2 pi i a(t_1+n)}-rho_j| / prod_{n=1}^N|e^{2 pi i a(t_0+n)}-rho_j|
CONSTANT_SCOPE: rho_j depend only on c1,c2,c3
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#Sec3@L589-L600 | P and its nonzero coefficients c2,c3 are those of the recurrence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.l41_factor
LEAN_NOTE: general degree factorization
NOTE: Polynomial factorization over C (named). Uses |e^{2 pi i a t}|=1 so the factor c2 and the e^{2 pi i a t} prefactors cancel in the ratio (|e^{2 pi i a (t_1+n)}| and |e^{2 pi i a(t_0+n)}| equal 1, c2 cancels between numerator and denominator since both products have N factors).

NODE: Sec3#circle-measure-Ca
KIND: step
TITLE: Preimage measure bound |{t in [0,1]: {sigma(s-at)} in A}| <= C_a|A|, C_a=ceil(a)/a
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L649-L662
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L649-L662
CONTRACT_ID: S2.Sec3.CaBound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0; s real; A subset [0,1] measurable; sigma in {-1,1}
SOURCE_QUANTIFIERS: a,s,sigma then measurable A subset [0,1]
SOURCE_CONCLUSION: |{t in [0,1]: {sigma(s-at)} in A}| <= C_a |A| with C_a=ceil(a)/a (at most ceil(a) preimages of a.e. point under a map of slope modulus a on branches)
CONSTANT_SCOPE: C_a depends only on a
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_measure_fract_pullback
LEAN_NOTE: -
NOTE: Elementary change of variables on the finitely many monotone branches of t->{sigma(s-at)} on [0,1] (at most ceil(a) branches since the image of [0,1] has length a). Modeled as a step because it is the only place the constant C_a enters and it drives the choice of delta.

NODE: Sec3#circle-bad-sets
KIND: step
TITLE: Bad sets B-tilde and B_{delta,j,N} and their measures (6 delta, 12 C_a delta)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L611-L665
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L611-L665
CONTRACT_ID: S2.Sec3.badSets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0<delta<1/100; N=N_k in N(a), k in E, N_k>100; |rho_j|=1 with rho_j=e^{2 pi i s_j}, s_j in [0,1)
SOURCE_QUANTIFIERS: delta, N, then j in J_1
SOURCE_CONCLUSION: B-tilde_{delta,N}={u in [0,1]: min{<u>/N,<u-ma>,<u-m/N>:1<=m<=N}<delta/N} has |B-tilde|<=2 delta+sum_{m=1}^N 4 delta/N=6 delta; B_{delta,j,N}={t in [0,1]:{s_j-at} in B-tilde} cup {t in [0,1]:{at-s_j} in B-tilde} has |B_{delta,j,N}|<=2 C_a|B-tilde|<=12 C_a delta
CONSTANT_SCOPE: bounds depend only on delta and a (C_a=ceil(a)/a), not on N or j
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#circle-measure-Ca
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-measure-Ca | source/arxiv-2607.26878v2-Revision.tex#Sec3@L649-L665 | transfers the measure bound for B-tilde through t->{+-(s_j-at)} with factor C_a each (two sets give 2 C_a)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_measure_badSet
LEAN_NOTE: with l41_bad_props
NOTE: Union bound plus |{u in [0,1]:<u-x><r}|=2r (r<1/2) (named). The two level-sets for each m (u-ma and u-m/N) give 4 delta/N per m. global-review-1 G-1: contract is for an arbitrary root rho_j=e^{2 pi i s_j}; the root supplier is Sec3#combine-delta (n=1) or Sec6#factor (general n); Sec3#factorization edge dropped.

NODE: Sec3#circle-reduce
KIND: step
TITLE: Reduction of circle-case products to the Prop 2.1 form (carrier change)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L600-L675
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L600-L675
CONTRACT_ID: S2.Sec3.circleReduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |rho_j|=1, rho_j=e^{2 pi i s_j}; t in [0,1] minus B_{delta,j,N}; u={s_j-at}, v={at-s_j}
SOURCE_QUANTIFIERS: t then u,v
SOURCE_CONCLUSION: prod_{k=1}^N|e^{2 pi i a(t+k)}-rho_j|=prod_{n=1}^N|e^{2 pi i a n}-e^{2 pi i u}|; prod_{n=-N}^{-1}|e^{2 pi i a(t+n)}-rho_j|=prod_{n=1}^N|e^{2 pi i v}-e^{2 pi i a n}|; and u,v in [0,1] satisfy the separation hypothesis of Prop 2.1 with alpha=a
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#circle-bad-sets
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-bad-sets | source/arxiv-2607.26878v2-Revision.tex#Sec3@L666-L668 | t outside B_{delta,j,N} means exactly that u and v are outside B-tilde, i.e. satisfy the separation condition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_fwd
LEAN_NOTE: with l41_bwd
NOTE: Source writes the first identity in form |e^{2 pi i a k}-e^{2 pi i {s_j-at}}| (L606-L610) and the second via v (L670-L675); uses |e^{-2 pi i (s_j-at)}|=1 and the symmetry t->-t, n->-n. The backward case uses u replaced by v with n<-->-n. global-review-1 G-1: Sec3#factorization edge dropped (root supplied by consumer).

NODE: eq:circle-bounds
KIND: display
TITLE: Circle-case two-sided bound eq:circle-bounds
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:circle-bounds@L676-L684
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:circle-bounds@L676-L684
CONTRACT_ID: S2.Sec3.circleBounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |rho_j|=1; 0<delta<1/100; N in N(a); t in [0,1] minus B_{delta,j,N}
SOURCE_QUANTIFIERS: delta, N, j in J_1, t, sign
SOURCE_CONCLUSION: p_2<=prod_{n=1}^N|e^{2 pi i a(t+-n)}-rho_j|<=p_1 for both signs, with p_1,p_2>0 independent of N and t
CONSTANT_SCOPE: p_1,p_2 depend on delta, a, rho_j only (via Prop 2.1 constants); not on N or t
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop2.1, Sec3#circle-reduce, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: prop2.1 | source/arxiv-2607.26878v2-Revision.tex#Sec3@L676-L684 | applied to u and v with alpha=a to bound each forward product
EDGE: Sec3#circle-reduce | source/arxiv-2607.26878v2-Revision.tex#Sec3@L666-L675 | supplies the rewrite and the hypotheses of Prop 2.1 for u,v
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L611-L615 | N=N_k with k in E and N_k>100 as required by the proposition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_circle
LEAN_NOTE: -
NOTE: Note: the proof uses only Prop 2.1 (not Cor 2.3), although the sentence at L563-L566 mentions both.

NODE: Sec3#offcircle-setup
KIND: step
TITLE: Off-circle data: phi_j, L_j<=2 pi/|1-|rho_j||, I_j, |a-p/N|<=1/N^2, gcd(p,N)=1
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L687-L706
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L687-L706
CONTRACT_ID: S2.Sec3.offcircleSetup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |rho_j| != 1; phi_j(x)=log|e^{2 pi i x}-rho_j|; N=N_k in N(a); p=p_k
SOURCE_QUANTIFIERS: j in J_2 then N in N(a)
SOURCE_CONCLUSION: phi_j is C^1 and 1-periodic on R; L_j=||phi_j'||_inf<=2 pi/|1-|rho_j||; I_j=int_0^1 phi_j; |a-p/N|<=1/(N N_{k+1})<=1/N^2 and gcd(p,N)=1
CONSTANT_SCOPE: L_j, I_j depend only on rho_j; no dependence on N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L698-L706 | approximation bound ∣a-p_k/N_k∣<=1/(N_kN_{k+1}) and N_k<=N_{k+1} give 1/N^2; coprimality of convergent numerators and denominators
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_phi_deriv_bound
LEAN_NOTE: -
NOTE: gcd(p_k,N_k)=1 follows from the determinant identity (cf-setup) — asserted. Differentiability of phi_j: |e^{2 pi i x}-rho_j| >= ||rho_j|-1| > 0. global-review-1 G-1: Sec3#factorization edge dropped (root supplied by consumer).

NODE: eq:riemsum
KIND: display
TITLE: Shifted Riemann-sum estimate (eq:riemsum)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemsum@L707-L720
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemsum@L707-L720
CONTRACT_ID: S2.Sec3.riemsum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_j as in Sec3#offcircle-setup; gcd(p,N)=1; sigma in {-1,1}; t real
SOURCE_QUANTIFIERS: sigma, t, N
SOURCE_CONCLUSION: |sum_{n=1}^N phi_j(at+sigma np/N) - N I_j| <= L_j
CONSTANT_SCOPE: L_j independent of N,t,sigma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#offcircle-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#offcircle-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L707-L720 | uses periodicity, L_j and I_j, and coprimality of p and N
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_coprime_grid_sum
LEAN_NOTE: with w5_uniform_grid_sum
NOTE: Proof: coprimality + 1-periodicity reindexes the sum to sum_{m=0}^{N-1} phi_j(at+m/N); Lipschitz comparison with the integral over [at,at+1] (a left Riemann sum with mesh 1/N has error <=L_j/ (2) <= L_j) (named standard fact).

NODE: eq:riemansumcomponent
KIND: display
TITLE: Perturbation estimate by mean value theorem (eq:riemansumcomponent)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemansumcomponent@L721-L735
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemansumcomponent@L721-L735
CONTRACT_ID: S2.Sec3.riemsumComponent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_j as above; |a-p/N|<=1/N^2; t real; sigma in {-1,1}
SOURCE_QUANTIFIERS: sigma,t,N
SOURCE_CONCLUSION: |sum_{n=1}^N phi_j(a(t+sigma n)) - sum_{n=1}^N phi_j(at+sigma np/N)| <= L_j |a-p/N| sum n <= L_j (N+1)/(2N) <= L_j
CONSTANT_SCOPE: independent of N,t,sigma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#offcircle-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#offcircle-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L721-L735 | uses the Lipschitz constant L_j and the bound ∣a-p/N∣<=1/N^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_riemann_perturb_sum
LEAN_NOTE: -
NOTE: Mean value theorem on R (named).

NODE: Sec3#offcircle-sum-bound
KIND: step
TITLE: Combined sum estimate |sum phi_j(a(t+sigma n))-N I_j|<=2L_j
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743
CONTRACT_ID: S2.Sec3.offcircleSum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_j,L_j,I_j as above; t in [0,1]; sigma in {-1,1}
SOURCE_QUANTIFIERS: sigma, t in [0,1], N in N(a)
SOURCE_CONCLUSION: |sum_{n=1}^N phi_j(a(t+sigma n))-N I_j|<=2 L_j
CONSTANT_SCOPE: independent of N,t,sigma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:riemsum, eq:riemansumcomponent
ROUTES: -
ROUTE_FOR: -
EDGE: eq:riemsum | source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743 | first of two terms in the triangle inequality
EDGE: eq:riemansumcomponent | source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743 | second term in the triangle inequality
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_riemann_sum
LEAN_NOTE: -
NOTE: -

NODE: eq:offcircle-ratio-2
KIND: display
TITLE: Off-circle ratio bound eq:offcircle-ratio-2 (e^{-4L_j} to e^{4L_j})
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:offcircle-ratio-2@L744-L758
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:offcircle-ratio-2@L744-L758
CONTRACT_ID: S2.Sec3.offcircleRatio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |rho_j| != 1; N in N(a); t_0,t_1 in [0,1]
SOURCE_QUANTIFIERS: t_0,t_1 then N
SOURCE_CONCLUSION: C_2^{(j)}:=e^{-4L_j} <= prod_{n=-N}^{-1}|e^{2 pi i a(t_1+n)}-rho_j| / prod_{n=1}^N|e^{2 pi i a(t_0+n)}-rho_j| <= e^{4L_j}=:C_1^{(j)}, constants independent of N
CONSTANT_SCOPE: C_1^{(j)}, C_2^{(j)} depend only on rho_j
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#offcircle-sum-bound
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#offcircle-sum-bound | source/arxiv-2607.26878v2-Revision.tex#Sec3@L744-L758 | apply sum bound at (t_0,+1) and (t_1,-1), subtract, exponentiate (∣prod∣=exp of sum of phi_j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w5_offcircle_ratio
LEAN_NOTE: -
NOTE: No restriction on the good set for off-circle roots.

NODE: Sec3#combine-delta
KIND: step
TITLE: Choice of delta, definition of P(N), and its measure bound
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781
CONTRACT_ID: S2.Sec3.combineDelta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon in (0,1/2); J_1={j:|rho_j|=1}, J_2={j:|rho_j|!=1}; |B_{delta,j,N}|<=12 C_a delta
SOURCE_QUANTIFIERS: epsilon, then delta, then N in N(a)
SOURCE_CONCLUSION: delta=min{1/200,epsilon/(24 C_a)} satisfies 0<delta<1/100; P(N)=[0,1] minus union_{j in J_1} B_{delta,j,N} has |[0,1]\P(N)|<=24 C_a delta<=epsilon, hence |P(N)|>=1-epsilon
CONSTANT_SCOPE: delta depends only on epsilon and a; P(N) depends on N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#circle-bad-sets, Sec3#factorization
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-bad-sets | source/arxiv-2607.26878v2-Revision.tex#Sec3@L774-L781 | union bound over ∣J_1∣<=2 bad sets of measure at most 12 C_a delta each
EDGE: Sec3#factorization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L766 | J_1 (indices with modulus-1 roots) is defined from the roots rho_j of the factorization
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.l41_multiset
LEAN_NOTE: general root multiset
NOTE: Parameter/witness choice; the measurability of P(N) is implicit.

NODE: Sec3#combine-constants
KIND: step
TITLE: Combining the two cases: constants C_1, C_2
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834
CONTRACT_ID: S2.Sec3.combineConstants
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t_0,t_1 in P(N); R_{j,N}(t_0,t_1) the j-th ratio; bounds eq:circle-bounds on J_1 and eq:offcircle-ratio-2 on J_2
SOURCE_QUANTIFIERS: epsilon, delta, then N, then t_0,t_1 in P(N)
SOURCE_CONCLUSION: prod_{n=-N}^{-1}|P(t_1+n)|/prod_{n=1}^N|P(t_0+n)| = prod_{j=1,2}R_{j,N}; for j in J_1 p_2/p_1<=R<=p_1/p_2; for j in J_2 C_2^{(j)}<=R<=C_1^{(j)}; hence C_2<=ratio<=C_1 with C_2=prod_{J_1}p_2^{(j)}/p_1^{(j)} prod_{J_2}C_2^{(j)}, C_1=prod_{J_1}p_1^{(j)}/p_2^{(j)} prod_{J_2}C_1^{(j)}; constants positive and depend only on epsilon,c1,c2,c3,a
CONSTANT_SCOPE: C_1,C_2 depend only on epsilon,c_1,c_2,c_3,a; independent of N,t_0,t_1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#factorization, eq:circle-bounds, eq:offcircle-ratio-2, Sec3#combine-delta
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#factorization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L795-L797 | product formula ratio = prod_j R_{j,N}
EDGE: eq:circle-bounds | source/arxiv-2607.26878v2-Revision.tex#Sec3@L798-L805 | bounds on R_{j,N} for j in J_1 by p_2/p_1 and p_1/p_2
EDGE: eq:offcircle-ratio-2 | source/arxiv-2607.26878v2-Revision.tex#Sec3@L806-L811 | bounds on R_{j,N} for j in J_2
EDGE: Sec3#combine-delta | source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L784 | t_0,t_1 in P(N) places both outside every circle-case bad set B_{delta,j,N}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.l41_multiset
LEAN_NOTE: -
NOTE: Dependence of p_1^{(j)},p_2^{(j)} on delta (hence epsilon) is what makes C_1,C_2 depend on epsilon; delta fixed before N.

NODE: Sec3
KIND: lemma
TITLE: Lemma 2.4 (Sec3): uniform ratio bound for P along forward and backward orbits
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L582
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L587-L834
CONTRACT_ID: S2.Sec3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a not in Q; P as in eq:ch3_relation; N(a) subset N the infinite set of denominators N_k, k in E, N_k>100 (from Prop 2.1); a>0 (normalization of sec2#normalization; used in C_a=ceil(a)/a)
SOURCE_QUANTIFIERS: a; then epsilon in (0,1/2); then constants C_1,C_2>0; then for each N in N(a) a set P(N) subset [0,1]; then all t_0,t_1 in P(N)
SOURCE_CONCLUSION: exist C_1,C_2>0 depending only on epsilon,c_1,c_2,c_3,a (not N), and for each N in N(a) a set P(N) subset [0,1] with |P(N)|>=1-epsilon such that for all N in N(a), t_0,t_1 in P(N): C_2 <= prod_{n=-N}^{-1}|P(t_1+n)| / prod_{n=1}^N|P(t_0+n)| <= C_1
CONSTANT_SCOPE: C_1,C_2 depend only on epsilon,c_1,c_2,c_3,a and precede N; P(N) may depend on N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#combine-delta, Sec3#combine-constants, sec2#relation, sec2#cf-setup, sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#combine-delta | source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781 | supplies the sets P(N) and the bound ∣P(N)∣>=1-epsilon
EDGE: Sec3#combine-constants | source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834 | supplies C_1,C_2 and the two-sided bound for t_0,t_1 in P(N)
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584 | P and its coefficients are those of eq:ch3_relation
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584 | N(a) is the set of denominators defined in the cf-setup
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L649-L662 | C_a=ceil(a)/a requires a>0; the lemma text itself prints only a not in Q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.lemma41
LEAN_NOTE: n=1 instance of Lemma 4.1
NOTE: Relation to Sec6 (owned by slice B): Sec6 (L1253) is stated as "Extension of Lemma Sec3" and is the n=1 instance of the Laurent-polynomial lemma (P_1 = P); its proof (L1308-L1318) re-uses the Sec3 constructions (bad set B_{delta,j,N} with |B|<=12 C_a delta, delta choice with factor d). NOTE ONLY: no edge from Sec6 to Sec3 is added here since this slice cannot see that the Sec6 proof formally invokes the Sec3 STATEMENT rather than its proof constructions; slice B decides. The Sec3 proof uses Prop 2.1 only, not Cor 2.3.

NODE: rem:sequence
KIND: claim
TITLE: Remark: suffices to contradict the decay along a subsequence in N(a)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
CONTRACT_ID: S2.sequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C_1,C_2 independent of N (Sec3, or Sec6 for P_n); eq:L2decay holds along the full sequence in Z
SOURCE_QUANTIFIERS: subsequence of N(a)
SOURCE_CONCLUSION: it suffices to contradict eq:L2decay along a subsequence of N(a), since eq:L2decay holds along every subsequence
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:L2decay
ROUTES: -
ROUTE_FOR: -
EDGE: eq:L2decay | source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838 | a limit along all integers is a limit along every subsequence of N(a)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta2_frame
LEAN_NOTE: subsequence argument inside the decay frame
NOTE: Used in slice B Sections 3.1-3.3 to pass to a subsequence N_l (L902). global-review-1 G-1: Sec3 edge dropped; N-independence of C1,C2 supplied by Sec3 via subsec3.2#lower-bound/subsec3.3#lem-ratio (n=1) and by Sec6 via sec4#case* (general n).

NODE: thm:32
KIND: theorem
TITLE: Theorem 3.1: symmetric (3,2) configuration is linearly independent
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thm:32@L847-L849
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-proof@L851-L1133
CONTRACT_ID: paper.thm31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R), g != 0; Lambda_0={(0,0),(0,1),(0,-1),(a,b),(a,-b)} with real a,b, ab != 0
SOURCE_QUANTIFIERS: forall nonzero g in L^2(R); forall real a,b with ab != 0
SOURCE_CONCLUSION: G(g,Lambda_0) (printed as G(g,Lambda)) is linearly independent (over the Finset subtype of Lambda_0; five distinct points)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/Thm31.lean
FROZEN_DECL: HRTSym.thm31
FROZEN_ANCHOR_ID: Thm31_v1
FROZEN_ABI_SHA256: ec1a2be106f1eeef6c371be403a03b2623dcd8a2e55e226e8be65b6fd28d544f
DEPS: -
ROUTES: thm:32#route-sec3, thm:32#route-thmA
ROUTE_FOR: -
EDGE: thm:32#route-sec3 | source/arxiv-2607.26878v2-Revision.tex#sec3-proof@L851-L1133 | route 1: Section 3 proof (regimes b rational, v rational, a,b,v irrational) plus the a-rational regime attributed to the cited paper
EDGE: thm:32#route-thmA | source/arxiv-2607.26878v2-Revision.tex#intro-thmA-remark@L265-L268 | route 2: Theorem A at n=1 completes the symmetric (3,2) case (printed remark)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thm31
LEAN_NOTE: sealed frozen anchor
NOTE: Statement prints Lambda where Lambda_0 is meant (Lambda is the normalized configuration of Section 2). FROZEN anchor ThmA 31 identity only. SOURCE_GAP: which cases OP19 settles is not printed (L858-L860); the a-rational regime is read by complement and modeled by thm:32#case-a-rational (project route R-1). global-review-1 G-2 (orchestrator ruling): two source-supported routes. route-sec3 covers a rational only via ext:okoudjou2019.thm6 (DISPUTED) and pulls sec2#relation-coeffs-nonzero -> ext:demeter2012; route-thmA is the same statement as review:two-lines at n=1 (F={-1,0,1}, b1=b, b2=-b) and needs neither. P prints at L265-L268 that Theorem A at n=1 gives the symmetric (3,2) case.

NODE: thm:32#case-split
KIND: step
TITLE: Case split of the parameters (a,b>0) into the four regimes
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860
CONTRACT_ID: B.thm32.casesplit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b>0, v=ab; regimes: (R0) a rational; (R1) a irrational, b rational; (R2) a,b irrational, v rational; (R3) a,b,v irrational
SOURCE_QUANTIFIERS: forall a,b>0
SOURCE_CONCLUSION: every a,b>0 lies in at least one of R0,R1,R2,R3 (R0 := a rational, the residual regime attributed to OP19 by complement, L857-L860; if a irrational and b rational then R1, if a,b irrational and v rational then R2, else R3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860 | parameters a,b>0 come from the normalization
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1
NOTE: SOURCE_GAP: the source never states which cases ext:okoudjou2019.thm6 settles; the text lists only regimes (1)-(3) as left open, so the residual case is read as a rational (any b). Wording 'Together with the cases settled in [OP]' (L859). Note sec4#case4 (n=1) would also prove a rational, b irrational; that alternative is not modeled. Exhaustion is elementary logic.

NODE: thm:32#case-a-rational
KIND: step
TITLE: Residual regime R0 (a rational, any b>0, a>0) of Theorem 3.1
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
DEPS: ext:okoudjou2019.thm6
ROUTES: -
ROUTE_FOR: -
EDGE: ext:okoudjou2019.thm6 | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L858-L860 | cases of the (3,2) configuration settled in the cited paper are used for the residual a-rational regime
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1
NOTE: SOURCE_GAP: P attributes the a-rational regime to ext:okoudjou2019.thm6 only by complement (L267-L269, L855-L858); see project route R-1 global-review-1: confined to thm:32#route-sec3; route-thmA covers the a-rational case with no OP19 input.

NODE: eq:ch4_ab_modulus
KIND: display
TITLE: Modulus relation ∣P g(t)∣=∣Q g(t-1)∣ on S+Z
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
CONTRACT_ID: B.eq.ch4modulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a.e. recurrence g P_* = g(.-1) Q holds at every point of S+Z, P_*,Q as supplied by the consumer; S from Section 2
SOURCE_QUANTIFIERS: t in S+Z
SOURCE_CONCLUSION: ∣P(t)g(t)∣=∣Q(t)g(t-1)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865 | recurrence holds on S+Z (S+Z subset Omega)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_setup
LEAN_NOTE: modulus recurrence at general n
NOTE: global-review-1 G-1: sec2#relation edge dropped; P_*,Q supplied by the consumer.

NODE: subsec3.1#lattice
KIND: step
TITLE: Normalized five-point set lies in a full-rank lattice Z x (a/q)Z
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L871-L882
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L871-L882
CONTRACT_ID: B.subsec31.lattice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: b=p/q rational, q in N, a>0, v=ab
SOURCE_QUANTIFIERS: a,b>0
SOURCE_CONCLUSION: Lambda={(0,0),(0,a),(0,-a),(1,v),(1,-v)} subset diag(1,a/q) Z^2, a full-rank lattice (a>0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L871-L874 | form of the normalized configuration Lambda
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1/R-2: no lattice argument
NOTE: Routine but isolates the exact hypothesis of Linnell's theorem. NOT reused in Section 4: sec4#case1 prints its own lattice inclusion for Lambda^_n (sec4#case1#lattice).

NODE: subsec3.1
KIND: claim
TITLE: Case a irrational, b rational: linear independence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L870
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L870-L886
CONTRACT_ID: B.subsec31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0!=g in L^2(R); normalized Lambda; b rational (a>0); a irrational (printed in heading L868, unused in the proof L870-L886)
SOURCE_QUANTIFIERS: forall g; a,b>0, b rational
SOURCE_CONCLUSION: G(g,Lambda) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.1#lattice, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.1#lattice | source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L871-L882 | lattice inclusion
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L882-L885 | Linnell: finite subset of full-rank lattice gives independence for nonzero L^2 g
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1/R-2: Linnell not used
NOTE: Proof never uses a irrational; heading assumes it. Pure application of Linnell, no contradiction hypothesis or S needed.

NODE: subsec3.2#periodicity
KIND: step
TITLE: ∣Q∣ is q-periodic when v=p/q
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898
CONTRACT_ID: B.subsec32.periodicity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v=p/q rational, p,q coprime; Q(t)=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}
SOURCE_QUANTIFIERS: t in S+Z, j in Z
SOURCE_CONCLUSION: ∣Q(t+j+-q)∣=∣Q(t+j)∣; T(t)=prod_{j<q}∣Q(t+j)∣ positive continuous bounded q-periodic on S+Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898 | S+Z contains no zero of Q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta2_period_Q_rat
LEAN_NOTE: -
NOTE: T(t) is introduced but not used later in the proof. global-review-1 G-1: sec2#relation edge dropped; only the two-term form of Q and positivity on S+Z are used.

NODE: subsec3.2#select
KIND: step
TITLE: Reverse-Fatou point and residue-class selection
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
CONTRACT_ID: B.subsec32.select
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in N; N' infinite subset of N; measurable sets P(N) in [0,1] with |P(N)|>=1-epsilon for N in N'; |S|>0, epsilon<|S|/2 (q defines the residue classes; abstract form consumed by sec4#case2#select and sec4#case4#select with q from a=p/q, N'=N(2v))
SOURCE_QUANTIFIERS: fixed epsilon; N enumerated N_l
SOURCE_CONCLUSION: exists t0 in S, infinite L subset N, r in {0..q-1} with t0 in S cap P(N_l), N_l=k_l q+r, k_l->infinity along L
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L906 | S has positive measure
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L911-L915 | working along a subsequence of N is harmless
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w6_reverse_fatou_residue_selection
LEAN_NOTE: -
NOTE: Reverse Fatou (∣limsup A_l∣>=limsup∣A_l∣ on finite measure) and pigeonhole on residues named here; textbook facts. G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (sec4#case2#select, sec4#case4#select say "using the point-and-residue subsequence selection from Section 3.2" L1426-L1432, L1494). global-review-1 G-1: Sec3 edge dropped; hypotheses made abstract. The n=1 supplier of C2 and P(N_l) is the claim subsec3.2 (edge added there).

NODE: subsec3.2#orbit
KIND: step
TITLE: Orbit iteration identities and their product (∣g(t0+N)∣∣g(t0-N-1)∣)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
CONTRACT_ID: B.subsec32.orbit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t0 in S; P_* a function nonvanishing on S+Z and Q with |P_*(t) g(t)|=|Q(t) g(t-1)| on S+Z (P_*=P for n=1, P_*=P_n in Section 4); N=N_l
SOURCE_QUANTIFIERS: l in L
SOURCE_CONCLUSION: eqs 4.1.2forward, 4.1.2backward and their product (4.1.2backfor), separating ∣P(t0)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:ch4_ab_modulus
ROUTES: -
ROUTE_FOR: -
EDGE: eq:ch4_ab_modulus | source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L931 | iterating the modulus relation forward and backward along the orbit of t0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w6_orbit_forward
LEAN_NOTE: with w6_orbit_backward
NOTE: G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (L1434 "the same orbit iteration"; sec4#case2#lower-bound, sec4#case4#orbit use P_n).

NODE: subsec3.2#block-cancel
KIND: step
TITLE: Periodic block cancellation of the Q-quotient
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
CONTRACT_ID: B.subsec32.blockcancel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h an arbitrary positive q-periodic function on S+Z (h=|Q| in Section 3.2 and case (2); h=|P_n| in case (4), "roles exchanged"); N_l=k_l q+r with r fixed
SOURCE_QUANTIFIERS: l in L
SOURCE_CONCLUSION: prod_{j=0}^{N_l} h(t0+j) / prod_{j=-N_l}^{-1} h(t0+j) = prod_{j=0}^{r} h(t0+j) / prod_{j=-r}^{-1} h(t0+j), positive and independent of l (in Section 3.2 h=|Q|)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.2#periodicity, subsec3.2#select
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.2#periodicity | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955 | complete q-blocks cancel
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955 | residue r fixed along L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w6_periodic_block_cancellation
LEAN_NOTE: -
NOTE: G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (sec4#case4#P-cancel EDGE: same block cancellation with the roles of P and Q exchanged, L1532-L1542).

NODE: subsec3.2#lower-bound
KIND: step
TITLE: Uniform positive lower bound c_* for ∣g(t0+N_l)∣∣g(t0-N_l-1)∣
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L968
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L968
CONTRACT_ID: B.subsec32.lowerbound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Sec3 lower bound C2 on the P-ratio for t0 in P(N_l)
SOURCE_QUANTIFIERS: l in L
SOURCE_CONCLUSION: ∣g(t0+N_l)∣∣g(t0-N_l-1)∣ >= c_*>0 with c_*=C2∣g(t0-1)∣^2∣P(t0)∣^{-1} prod_{0..r}∣Q∣/prod_{-r..-1}∣Q∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.2#orbit, subsec3.2#block-cancel, Sec3, sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.2#orbit | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L962 | product identity gives P-ratio and Q-ratio factors
EDGE: subsec3.2#block-cancel | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L962 | Q-ratio is a fixed positive constant
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L958 | P-ratio bounded below by C2 since t0 in P(N_l) (t0=t1)
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L968-L969 | nonvanishing of g,P,Q on S+Z gives c_*>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_coreA
LEAN_NOTE: proved at general n
NOTE: -

NODE: subsec3.2
KIND: claim
TITLE: Case a,b irrational, v rational: linear independence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L889-L892
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L890-L975
CONTRACT_ID: B.subsec32
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0!=g in L^2(R); normalized Lambda with a,b irrational, v=p/q rational; assume dependence relation eq:ch3_relation (contradiction)
SOURCE_QUANTIFIERS: forall g; a,b>0 with a irrational, v rational
SOURCE_CONCLUSION: G(g,Lambda) linearly independent (contradiction with eq:L2decay)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation, sec2#good-set, subsec3.2#select, subsec3.2#lower-bound, rem:sequence, Sec3
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L889-L892 | hypothetical dependence relation
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L969-L972 | decay (eq:L2decay) at t0 in S as N_l->infinity
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915 | choice of t0, L, r
EDGE: subsec3.2#lower-bound | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L968 | fixed positive lower bound
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L969-L972 | contradiction along subsequence L suffices
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L958 | n=1 supplier of C2 and of the family P(N_l) for subsec3.2#select
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_caseA_rat
LEAN_NOTE: n=1 instance (R-1)
NOTE: Final contradiction (decay vs c_*) modeled in this node.

NODE: subsec3.3#Q-polar
KIND: step
TITLE: Polar form of Q with real r1,r2>0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L981-L987
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L981-L987
CONTRACT_ID: B.subsec33.Qpolar
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d1,d2 nonzero; Q(t)=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Q(t)=e^{2 pi i(-vt+theta)}(r1+r2 e^{2 pi i(2vt+theta')}), r1,r2>0, theta,theta' in [0,1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_conj_polar
LEAN_NOTE: with ta1_key_rel
NOTE: Algebraic but its exact form feeds the conjugate identity. global-review-1 G-1: sec2#relation edge dropped; d1,d2 != 0 supplied by sec2#relation at the n=1 claim subsec3.3 and for sec4#case3#points by its consumer (lem:vanish at sec4#proof-thmA, the case split at review:two-lines#r2).

NODE: subsec3.3#choose-n
KIND: application
TITLE: Mean-ergodic choice of n' with ∣S cap F^{-1}S∣>0, n'>theta'+v
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
CONTRACT_ID: B.subsec33.choosen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v irrational (1/v irrational); F_n(t)={-t-theta'/v+n/v} measure preserving; S positive measure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: exists n'>theta'+v with ∣S cap F_{n'}^{-1}(S)∣>0; F:=F_{n'}, A:=S cap F^{-1}S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#Q-polar, ext:mean-ergodic, sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#Q-polar | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L993-L996 | theta' defining F_n
EDGE: ext:mean-ergodic | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L997-L1004 | Cesaro averages of ∣S cap F_n^{-1}(S)∣ tend to ∣S∣^2
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L997-L1004 | S has positive measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_pair_param
LEAN_NOTE: R-7: no mean ergodic theorem
NOTE: SOURCE_GAP (minor): identification F_n = rotation(1/v)^n composed with F_0 and passage from the mean ergodic theorem to the limit ∣S∣^2 are stated, not derived. Measure preservation of each F_n (reflection plus translation mod 1) is asserted.

NODE: subsec3.3#select-points
KIND: step
TITLE: Reverse-Fatou choice of t0,t1=F(t0),m and infinite N_{t0}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
CONTRACT_ID: B.subsec33.selectpoints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon<|A|/4; a family P_*(N) of measurable subsets of [0,1] with measure >=1-epsilon (P(N) of Sec3 for n=1; P_n(N) of Sec6 in Section 4); G_N=P_*(N) cap F^{-1}P_*(N)
SOURCE_QUANTIFIERS: fixed epsilon
SOURCE_CONCLUSION: t0 in A, infinite N_{t0} subset N with t0 in G_N, t1=F(t0) in S, integer m>=0 (m=floor(...)), N>m on N_{t0}; t0,t1 both in P(N)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#choose-n
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#choose-n | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1031 | F, A and n'>theta'+v (gives m>=0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_caseB
LEAN_NOTE: proved inside the general-n case
NOTE: Reverse Fatou, floor identity m>=0 are routine; same pattern as subsec3.2#select. G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (sec4#case3#points L1452-L1458 "using P_n(N) in place of P(N) and Lemma Sec6 in place of Lemma Sec3"). global-review-1 G-1: Sec3 edge dropped; P(N) family supplied by the consumer.

NODE: subsec3.3#lem-ratio
KIND: step
TITLE: Sec3 lower bound with t0,t1 both in P(N): eq:lem-ratio
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041
CONTRACT_ID: B.subsec33.lemratio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t0,t1 in P(N), N in N_{t0}
SOURCE_QUANTIFIERS: N in N_{t0}
SOURCE_CONCLUSION: prod_{j=-N}^{-1}∣P(t1+j)∣ / prod_{j=1}^{N}∣P(t0+j)∣ >= C2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3, subsec3.3#select-points
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041 | application with distinct points t0,t1 in P(N)
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041 | t0,t1 in P(N) for N in N_{t0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_L41
LEAN_NOTE: -
NOTE: -

NODE: subsec3.3#conjugate-identity
KIND: step
TITLE: Conjugate trick: ∣Q(t1+m-j)∣=∣Q(t0+j)∣ for all j
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1052
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1052
CONTRACT_ID: B.subsec33.conjugate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Q polar form with r1,r2 real; t1=F(t0); m integer
SOURCE_QUANTIFIERS: j in Z
SOURCE_CONCLUSION: 2v(t1+m-j)+theta'=-(2v(t0+j)+theta')+2n', hence ∣Q(t1+m-j)∣=∣Q(t0+j)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#Q-polar, subsec3.3#select-points
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#Q-polar | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1049-L1052 | reality of r1,r2 makes ∣r1+r2e^{i phi}∣ even in phi
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1048 | definitions of t1 and m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_Q_conj
LEAN_NOTE: -
NOTE: The identity is fully derived at L1043-L1052; L988-L990 only attributes the name "conjugate trick" to Demeter (demeter2010linear); citation kept as attribution only.

NODE: subsec3.3#orbit-identities
KIND: step
TITLE: Orbit identities at t0 and t1 and their product thm2final
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1055-L1095
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1055-L1095
CONTRACT_ID: B.subsec33.orbit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N in N_{t0}, N>m; K=(prod_{j=0}^{m}|Q(t1+j)|)^{-1}; P_* any function with |P_* g(t)|=|Q g(t-1)| on S+Z (P for n=1; P_n in Section 4, L1465-L1469)
SOURCE_QUANTIFIERS: N in N_{t0}
SOURCE_CONCLUSION: ∣g(t0+N)∣∣g(t1-N+m-1)∣ = ∣g(t0-1)∣∣g(t1-1)∣/K * prod_{-N+m}^{-1}∣P(t1+j)∣ / prod_0^N∣P(t0+j)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:ch4_ab_modulus, subsec3.3#conjugate-identity, subsec3.3#select-points
ROUTES: -
ROUTE_FOR: -
EDGE: eq:ch4_ab_modulus | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1056-L1071 | iterating forward from t0 and backward from t1
EDGE: subsec3.3#conjugate-identity | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1072-L1085 | equates the Q-products at t0 and t1 up to the fixed factor K
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1056-L1058 | N in N_{t0}, N>m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_coreB
LEAN_NOTE: -
NOTE: G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (sec4#case3#boundary-estimate).

NODE: subsec3.3#boundary-estimate
KIND: step
TITLE: Boundary-factor estimate: lower bound c_* for ∣g(t0+N)∣∣g(t1-N+m-1)∣
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1125
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1125
CONTRACT_ID: B.subsec33.boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||P_*||_inf finite (P for n=1, P_n in Section 4); eq:lem-ratio with C2 (Sec3 for n=1, Sec6 in Section 4); m fixed
SOURCE_QUANTIFIERS: N in N_{t0}
SOURCE_CONCLUSION: ∣g(t0+N)∣∣g(t1-N+m-1)∣ >= C2∣g(t0-1)∣∣g(t1-1)∣/(K∣∣P∣∣_inf^m ∣P(t0)∣)=:c_*>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#orbit-identities, sec2#good-set, subsec3.3#select-points
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#orbit-identities | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1117 | starting identity thm2final
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1126-L1127 | nonvanishing of g,P,Q on S+Z gives c_*>0
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1100 | m and N>m are fixed by the selection of t0,t1; used directly in the estimate
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_coreB
LEAN_NOTE: -
NOTE: Omitted m boundary factors bounded by ∣∣P∣∣_inf^m (m=0 empty product). G1 (review slice-review-B): contract generalized from the n=1 objects to the abstract form so that Section 4 can consume it (sec4#case3#boundary-estimate L1465-L1469 "the corrected boundary-factor estimate"). global-review-1 G-1: subsec3.3#lem-ratio edge dropped; the premise eq:lem-ratio with C2 is supplied by the consumer (subsec3.3 at n=1).

NODE: subsec3.3
KIND: claim
TITLE: Case a,b,v irrational: linear independence via the conjugate trick
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L979-L981
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L980-L1133
CONTRACT_ID: B.subsec33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0!=g in L^2(R); normalized Lambda with a,b,v irrational; assume dependence relation (contradiction)
SOURCE_QUANTIFIERS: forall g; a,b>0 with a,b,v irrational
SOURCE_CONCLUSION: G(g,Lambda) linearly independent (contradiction with eq:L2decay)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation, subsec3.3#boundary-estimate, sec2#good-set, rem:sequence, subsec3.3#lem-ratio
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L979-L981 | hypothetical dependence relation
EDGE: subsec3.3#boundary-estimate | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1117-L1125 | fixed positive lower bound
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1127-L1131 | decay at t0,t1 in S with m fixed
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1127-L1131 | contradiction along N_{t0} suffices
EDGE: subsec3.3#lem-ratio | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1109-L1116 | n=1 supplier of the ratio premise of boundary-estimate
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_caseB
LEAN_NOTE: n=1 instance (R-1)
NOTE: Final contradiction modeled in this node.

NODE: review:real#coefficient-normalization
KIND: step
TITLE: Dependence relation among four points has coefficient of T_s g nonzero (restriction principle)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1171-L1176
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1171-L1176
CONTRACT_ID: B.corB.coefnorm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g real nonzero; Lambda~ four distinct points; dependence of G(g,Lambda~)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: after normalizing the coefficient of T_s g to 1, T_s g = c1 g + c2 M_1 g + c3 M_b T_a g with all of c1,c2,c3 nonzero (each 3-subset of the four distinct points {(0,0),(0,1),(s,0),(a,b)} is independent, L1171-L1172, L1598)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5#three-points-independent
ROUTES: -
ROUTE_FOR: -
EDGE: sec5#three-points-independent | source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1171-L1176 | each 3-subset of the four distinct points is independent, so the coefficient of T_s g and the other coefficients are nonzero
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-6: nonvanishing of all of c1,c2,c3 is not proved; corB_of_thm31 only splits on the coefficient of T_s g
NOTE: SOURCE_GAP: role of OP19 Cor.4 not derivable from the printed text (L1171-L1172 only names the restriction principle); the dependence-normalization (all three coefficients nonzero) follows from 3-point independence alone. Cor.4 edge retained to match the printed citation. global-review-1 G-4: Cor 4 edge removed; P proves Corollary B in full at L1194-L1200 from three-point independence (sec5#three-points-independent, which carries ext:heil1996 and ext:linnell1999).

NODE: review:real#conjugate-eliminate
KIND: step
TITLE: Conjugate the relation, reflect b->-b, subtract to get a five-point dependence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1173-L1181
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1195-L1200
CONTRACT_ID: B.corB.conj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g real-valued; T_s g = c1 g + c2 M_1 g + c3 M_b T_a g
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (c1-conj c1)g + c2 M_1 g - conj c2 M_{-1} g + c3 M_b T_a g - conj c3 M_{-b} T_a g = 0, a nontrivial dependence on {(0,0),(0,1),(0,-1),(a,b),(a,-b)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:real#coefficient-normalization
ROUTES: -
ROUTE_FOR: -
EDGE: review:real#coefficient-normalization | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1194-L1199 | coefficients with (c2,c3)!=(0,0) make the final dependence nontrivial
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.corB_of_thm31
LEAN_NOTE: -
NOTE: Uses that complex conjugation fixes T_s g and real g, and sends M_b T_a g to M_{-b} T_a g. Premise for nontriviality of the final dependence: (c2,c3)!=(0,0), discharged by the consumer (the case split in review:real#r6; review:real#coefficient-normalization in review:real#printed).

NODE: review:real
KIND: corollary
TITLE: Corollary B: real-valued four-point systems are linearly independent
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real@L289-L296
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201
CONTRACT_ID: paper.corB
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R) real-valued, g != 0; Lambda~={(0,0),(0,1),(s,0),(a,b)} four distinct points with abs != 0
SOURCE_QUANTIFIERS: forall real nonzero g; forall a,b,s real with abs != 0 (four distinct points)
SOURCE_CONCLUSION: G(g,Lambda~) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/CorB.lean
FROZEN_DECL: HRTSym.corB
FROZEN_ANCHOR_ID: CorB_v1
FROZEN_ABI_SHA256: 03ff5672e5f87533fea8f4c3f151ed3bb46d42cde83879a297fef52c59b9c5d0
DEPS: thm:32, review:real#conjugate-eliminate, review:real#coefficient-normalization
ROUTES: -
ROUTE_FOR: -
EDGE: thm:32 | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1199-L1200 | the produced five-point dependence contradicts Theorem 3.1
EDGE: review:real#conjugate-eliminate | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1195-L1200 | produces the five-point dependence
EDGE: review:real#coefficient-normalization | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1194-L1195 | nontriviality of the dependence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.corB
LEAN_NOTE: sealed frozen anchor
NOTE: Discussion L1137-1191 (affine symplectic reduction, metaplectic U_A, scope remarks) is not consumed by the proof; excluded in coverage.

NODE: eq:lambdan
KIND: definition
TITLE: Symmetric family Lambda_n
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lambdan@L1218-L1225
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lambdan@L1218-L1225
CONTRACT_ID: B.eq.lambdan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n>=1 integer; a,b real with ab!=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Lambda_n={(0,k): -n<=k<=n} cup {(a,b),(a,-b)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: family written inline in the thmA statement; no separate declaration
NOTE: -

NODE: sec4#normalization
KIND: step
TITLE: Section 4 normalization: reflection, relabeling and dilation D_a
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1239
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1239
CONTRACT_ID: B.sec4.normalization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lambda_n with ab!=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: WLOG a,b>0; G(g,Lambda_n) linearly independent iff G(D_a g,Lambda^_n) with Lambda^_n={(0,ka)}cup{(1,v),(1,-v)}, v=ab
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:lambdan
ROUTES: -
ROUTE_FOR: -
EDGE: eq:lambdan | source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1233 | configuration being normalized
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w11_core
LEAN_NOTE: -
NOTE: Source says 'again'; identical to Section 2 for n=1. G1 (slice-review-B): Section 4 prints its own reflection+dilation argument (L1227-L1239); edge to the n=1 node sec2#normalization dropped, this node is self-contained.

NODE: eq:ch6_relation
KIND: display
TITLE: Dependence relation g(t)P_n(t)=g(t-1)Q(t)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
CONTRACT_ID: B.eq.ch6relation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R) (the dilated window, renamed g); a,b>0, v=ab; G(g,Lambda^_n) has a nontrivial dependence; coefficients c_{-n..n},d1,d2 not all zero
SOURCE_QUANTIFIERS: a.e. t in R
SOURCE_CONCLUSION: g(t)P_n(t)=g(t-1)Q(t), P_n=sum_{k=-n}^{n} c_k e^{2 pi i k a t}, Q=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}
CONSTANT_SCOPE: c_k,d_1,d_2 independent of t
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250 | dilated configuration
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: global-review-1
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w11_core
LEAN_NOTE: normalized relation (finite F, extra phase, no shear) derived inside w11_core from w11_ae_of_not_li
NOTE: SOURCE_GAP: the derivation of the relation from a nontrivial dependence of G(g,Lambda^_n) is not written (L1240-L1250 only says it takes this form); analogous to sec2#relation-derive, which is n=1-specific. Edge to sec2#relation dropped (G1). Coefficients are only "not all zero" here (nonvanishing handled by lem:vanish). Status left PROPOSED: final form (edge to the n=1 node sec2#relation dropped, derivation marked SOURCE_GAP) differs from the reviewer proposal (generalize sec2#relation-derive or add a P_n node); needs re-review. global-review-1: accepted with contract fixes; derivation stays SOURCE_GAP.

NODE: Sec6#factor
KIND: step
TITLE: Degenerate d=0 case and factorization of P_n in omega=e^{2 pi i a t}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1273-L1297
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:factored@L1273-L1297
CONTRACT_ID: B.sec6.factor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P_n not identically zero; k_-,k_+ extreme nonzero coefficient indices, d=k_+-k_- <=2n
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: if d=0 quotient=1, P_n(N)=[0,1]; if d>0, ∣P_n(t)∣=∣c_{k_+}∣ prod_{j=1}^{d}∣e^{2 pi i a t}-rho_j∣, all rho_j != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_factor
LEAN_NOTE: -
NOTE: Fundamental theorem of algebra (polynomial factorization over C) in NOTE only.

NODE: Sec6#circle-roots
KIND: step
TITLE: Roots on the unit circle: bad sets B_{delta,j,N} and uniform product bounds
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1323
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1323
CONTRACT_ID: B.sec6.circle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J1={j:∣rho_j∣=1}; C_a=ceil(a)/a; delta=min{1/200,epsilon/(12 d C_a)}
SOURCE_QUANTIFIERS: N in N(a), j in J1
SOURCE_CONCLUSION: ∣B_{delta,j,N}∣<=12 C_a delta and for t outside it both prod_{m=1}^{N}∣e^{2 pi i a(t+-m)}-rho_j∣ have positive bounds independent of N,t
CONSTANT_SCOPE: constants depend on epsilon,a,rho_j only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6#factor, sec2#cf-setup, Sec3#circle-measure-Ca, Sec3#circle-bad-sets, Sec3#circle-reduce, eq:circle-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#factor | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1311 | roots rho_j and index sets J1,J2
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | N(a), E, D from the continued-fraction setup
EDGE: Sec3#circle-measure-Ca | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | measure bound of B_{delta,j,N} by 12 C_a delta uses C_a=ceil(a)/a
EDGE: Sec3#circle-bad-sets | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | construction of the bad set B_{delta,j,N} in the proof of Lemma Sec3
EDGE: Sec3#circle-reduce | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | reduction of the circle products to the Prop 2.1 form
EDGE: eq:circle-bounds | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | positive upper and lower product bounds outside the bad set
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_circle
LEAN_NOTE: -
NOTE: Re-pointed from the Sec3 lemma statement to the internal Sec3 constructions actually invoked ("the construction in the proof of Lemma Sec3", L1313-L1316); these slice-A nodes are stated for arbitrary |rho|=1 roots, so no generalization is needed. No edge from Sec6 to Sec3 itself.

NODE: Sec6#offcircle-roots
KIND: step
TITLE: Roots off the unit circle: ratio bounds e^{-4L_j}<=ratio<=e^{4L_j}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1340
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1340
CONTRACT_ID: B.sec6.offcircle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J2={j:∣rho_j∣!=1}; phi_j(x)=log∣e^{2 pi i x}-rho_j∣, L_j=∣∣phi_j'∣∣_inf
SOURCE_QUANTIFIERS: t0,t1 in [0,1], N in N(a), j in J2
SOURCE_CONCLUSION: e^{-4L_j} <= prod_{m=-N}^{-1}∣e^{2 pi i a(t1+m)}-rho_j∣ / prod_{m=1}^{N}∣e^{2 pi i a(t0+m)}-rho_j∣ <= e^{4L_j}
CONSTANT_SCOPE: L_j depends on rho_j only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6#factor, sec2#cf-setup, eq:offcircle-ratio-2
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#factor | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1328 | roots in J2
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340 | N(a)
EDGE: eq:offcircle-ratio-2 | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340 | the estimate eq:offcircle-ratio-2 gives e^{-4L_j}<=ratio<=e^{4L_j}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_off
LEAN_NOTE: -
NOTE: Re-pointed from the Sec3 lemma statement to eq:offcircle-ratio-2 (uniform Riemann sums) which is what L1328-L1340 invokes.

NODE: Sec6#assemble
KIND: step
TITLE: Define P_n(N), measure estimate, multiply root bounds
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357
CONTRACT_ID: B.sec6.assemble
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bounds for each root; ∣c_{k_+}∣ cancels in the quotient
SOURCE_QUANTIFIERS: N in N(a)
SOURCE_CONCLUSION: P_n(N)=[0,1] minus union_{j in J1} B_{delta,j,N} has measure >=1-12 d C_a delta>=1-epsilon and for t0,t1 in P_n(N) the quotient lies in [C2,C1]
CONSTANT_SCOPE: C1,C2 depend only on epsilon,a,coefficients of P_n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6#factor, Sec6#circle-roots, Sec6#offcircle-roots
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#factor | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1352-L1357 | factored form eq:factored; powers of ∣c_{k_+}∣ cancel
EDGE: Sec6#circle-roots | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357 | bad sets and circle-root bounds
EDGE: Sec6#offcircle-roots | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1352-L1357 | off-circle root bounds
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.l41_multiset
LEAN_NOTE: -
NOTE: -

NODE: Sec6
KIND: lemma
TITLE: Lemma 4.1: product estimates for Laurent polynomials P_n
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1273-L1357
CONTRACT_ID: paper.lemma41
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0 irrational; n>=1; P_n(t)=sum_{k=-n}^{n} c_k e^{2 pi i k a t} not identically 0; N(a) from the continued-fraction setup for any admissible (E,D); E infinite, D>0 as in sec2#cf-setup (Lean: E,D arbitrary, stronger)
SOURCE_QUANTIFIERS: forall a,n,coefficients with P_n!=0; forall 0<epsilon<1/2; exist C1,C2>0 (dependent on epsilon,a,coefficients); forall N in N(a): exists measurable P_n(N) in [0,1]
SOURCE_CONCLUSION: ∣P_n(N)∣>=1-epsilon and C2 <= prod_{m=-N}^{-1}∣P_n(t1+m)∣ / prod_{m=1}^{N}∣P_n(t0+m)∣ <= C1 for all t0,t1 in P_n(N)
CONSTANT_SCOPE: C1,C2 depend only on epsilon, a, c_k (and on the fixed admissible E,D of D-4, as in HRTSym.lemma41 where exists C1 C2 follows E,D); not on N
FROZEN_FILE: HRTSym/Frozen/Lemma41.lean
FROZEN_DECL: HRTSym.lemma41
FROZEN_ANCHOR_ID: Lemma41_v1
FROZEN_ABI_SHA256: bb61d429a09f9f20b341930ced564297f0c98631bb254bcc4c402211d425ea21
DEPS: Sec6#assemble, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#assemble | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357 | all steps
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271 | definition of N(a) over all admissible E,D (D-4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.lemma41
LEAN_NOTE: sealed frozen anchor
NOTE: FROZEN anchor Lemma41 v1. Sec3 is the n=1 case (Sec3 only has c1,c2,c3 nonzero).

NODE: rem:notuniform
KIND: claim
TITLE: Remark: constants may depend on degree; zero coefficients allowed if P_n not identically zero
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363
CONTRACT_ID: B.rem.notuniform
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma Sec6 as stated
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: constants may depend on d (no uniformity in n); individual coefficients may vanish provided P_n not identically 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363 | remark about the statement and proof of Sec6
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.lemma41
LEAN_NOTE: lemma41 allows zero coefficients when P_n is not identically zero
NOTE: Reached from sec4#case2 and sec4#case3, which apply Sec6 to P_n with possibly vanishing coefficients.

NODE: lem:vanish#nonzero-PQ
KIND: step
TITLE: P_n and Q are not identically zero
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382
CONTRACT_ID: B.lemvanish.nonzero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g!=0 satisfies eq:ch6_relation; coefficients not all zero
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P_n not identically 0 and Q not identically 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:ch6_relation
ROUTES: -
ROUTE_FOR: -
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382 | if one side vanishes identically, the relation forces g=0 a.e.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta2_trig_nonzero
LEAN_NOTE: with ta2_Q_nonzero
NOTE: Nonzero exponential polynomial has null zero set (analytic zeros) in NOTE; distinct frequencies give nonzero other side.

NODE: lem:vanish#one-coefficient
KIND: application
TITLE: Exactly one d_j nonzero is excluded by Linnell's lattice theorem
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1390
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1390
CONTRACT_ID: B.lemvanish.onecoef
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Q not identically 0; exactly one of d1,d2 nonzero, point (1,sigma v)
SOURCE_QUANTIFIERS: sigma in {-1,1}
SOURCE_CONCLUSION: remaining support {(0,ka)} cup {(1,sigma v)} lies in full-rank lattice [[0,1],[a,sigma v]]Z^2, so dependence is impossible
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:vanish#nonzero-PQ, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1385 | Q not identically zero so at least one d_j nonzero
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1386-L1390 | Linnell rules out a dependence supported on a full-rank lattice
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2: constant |Q| handled by relNoSol_degenerate
NOTE: -

NODE: lem:vanish
KIND: lemma
TITLE: Lemma: P_n not identically zero and d1 d2 != 0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1367-L1374
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1376-L1391
CONTRACT_ID: B.lemvanish
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0!=g in L^2(R) satisfies eq:ch6_relation with a,b>0 and coefficients not all zero
SOURCE_QUANTIFIERS: forall g, a,b>0, coefficients
SOURCE_CONCLUSION: P_n not identically 0 and d1 d2 != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:vanish#nonzero-PQ, lem:vanish#one-coefficient
ROUTES: -
ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382 | nonvanishing of P_n and Q
EDGE: lem:vanish#one-coefficient | source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1390 | both d1,d2 nonzero
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2: d1*d2 != 0 is not needed
NOTE: -

NODE: sec4#good-set
KIND: step
TITLE: Good set S for eq:ch6_relation: nonvanishing and decay
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1405
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1405
CONTRACT_ID: B.sec4.goodset
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g!=0 satisfies eq:ch6_relation; P_n not identically 0; d1 d2 != 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: exists measurable S subset [0,1], ∣S∣>0, recurrence holds on S+Z, g,P_n,Q nonvanishing on S+Z, and sup_{t in S}∣g(t+N)∣->0 as ∣N∣->infinity (eq:L2decay)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#good-set, eq:ch6_relation, lem:vanish, eq:L2decay
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1405 | construction as in Section 2 (Omega, A, Tonelli, Egorov)
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1405 | relation replacing eq:ch3_relation
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1400 | P_n and Q nonzero exponential polynomials so zero sets are null
EDGE: eq:L2decay | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1405 | decay statement is independent of P_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.decaySet_exists
LEAN_NOTE: -
NOTE: G1 (slice-review-B): sec2#omega/sec2#good-set contracts generalized to abstract nonzero exponential polynomials P_*,Q (source L1401: "as in Section 2").

NODE: sec4#case-split
KIND: step
TITLE: Four cases exhaust a,b>0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1565-L1567
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1565-L1567
CONTRACT_ID: B.sec4.casesplit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b>0, v=ab
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (1) b rational; (2) a irrational, v rational; (3) a,b,v irrational; (4) a rational, b irrational; these cover all a,b>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.relNoSol_of_parts
LEAN_NOTE: R-2 split: degenerate, alpha rational or irrational
NOTE: Elementary logic (b rational -> 1; else a rational -> 4; else v rational -> 2, else 3).

NODE: sec4#case1
KIND: claim
TITLE: Case (1): b rational, lattice argument
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1420
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1420
CONTRACT_ID: B.sec4.case1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: b=p/q rational; a>0; v=ap/q
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: G(g,Lambda^_n) linearly independent (no nontrivial dependence); Lambda^_n subset Z x (a/q)Z full rank
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#normalization, ext:linnell1999, sec4#case1#lattice
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1415 | Lambda^_n form
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1418-L1420 | Linnell's theorem for full-rank lattices
EDGE: sec4#case1#lattice | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1418 | Lambda^_n inside the full-rank lattice Z x (a/q)Z; Linnell then applies
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2: Linnell not used
NOTE: Source label HRT 'in this case'.

NODE: sec4#case1#lattice
KIND: step
TITLE: Lambda^_n lies in the full-rank lattice Z x (a/q)Z when b=p/q
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417
CONTRACT_ID: B.sec4.case1.lattice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: b=p/q, q in N, a>0, v=ab=ap/q; Lambda^_n={(0,ka):-n<=k<=n} cup {(1,v),(1,-v)}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Lambda^_n subset Z x (a/q)Z (full rank since a>0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417 | form of Lambda^_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2: no lattice argument
NOTE: Proposed by slice-review-B (G1): the Section 4 lattice inclusion is printed directly (L1411-L1417) and is for 2n+3 points, so it is not the n=1 statement of subsec3.1#lattice.

NODE: sec4#case2#select
KIND: step
TITLE: Case (2): point and residue-class selection with sets P_n(N)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1432
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1432
CONTRACT_ID: B.sec4.case2.select
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a irrational, v=p/q; epsilon<∣S∣/2; sets P_n(N) from Sec6
SOURCE_QUANTIFIERS: fixed epsilon
SOURCE_CONCLUSION: exists t0 in S, r, increasing N_l in N(a) with t0 in P_n(N_l), N_l=r mod q
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6, lem:vanish, sec4#good-set, subsec3.2#select
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | sets P_n(N_l) of measure >=1-epsilon
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | supplies hypothesis P_n not identically 0 of Sec6
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1432 | S of positive measure
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1426-L1432 | point-and-residue subsequence selection from Section 3.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_caseA
LEAN_NOTE: -
NOTE: -

NODE: sec4#case2#lower-bound
KIND: step
TITLE: Case (2): periodic cancellation and Sec6 lower bound
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1449
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1449
CONTRACT_ID: B.sec4.case2.lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ∣Q∣ q-periodic; t0 in P_n(N_l)
SOURCE_QUANTIFIERS: l
SOURCE_CONCLUSION: ∣g(t0+N_l)∣∣g(t0-N_l-1)∣ >= C2∣g(t0-1)∣^2∣P_n(t0)∣^{-1} prod_{0..r}∣Q∣/prod_{-r..-1}∣Q∣ >0, independent of l
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.2#orbit, subsec3.2#block-cancel, subsec3.2#periodicity, sec4#case2#select, Sec6, eq:ch6_relation, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.2#orbit | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1436 | same orbit iteration, with P_n for P and eq:ch6_relation
EDGE: subsec3.2#block-cancel | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1436 | same periodic cancellation of the Q-quotient
EDGE: subsec3.2#periodicity | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1423-L1423 | Q is q-periodic
EDGE: sec4#case2#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1445 | point t0 and residue r
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1436-L1445 | lower bound C2 on the P_n-ratio with t0=t1
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1436 | relation iterated
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1445-L1449 | nonvanishing on S+Z gives positivity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_coreA
LEAN_NOTE: -
NOTE: -

NODE: sec4#case2
KIND: claim
TITLE: Case (2): a irrational, v rational, contradiction
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1422-L1424
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1422-L1449
CONTRACT_ID: B.sec4.case2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a irrational, v=p/q rational; dependence eq:ch6_relation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: contradiction with eq:L2decay
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#case2#lower-bound, sec4#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#case2#lower-bound | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1433-L1449 | fixed positive lower bound
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1447-L1450 | decay at t0 in S
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1447-L1450 | contradiction along subsequence suffices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_caseA_rat
LEAN_NOTE: -
NOTE: -

NODE: sec4#case3#points
KIND: step
TITLE: Case (3): conjugate-trick points t0,t1,m,K with P_n(N)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469
CONTRACT_ID: B.sec4.case3.points
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b,v irrational; Q two-term (same as n=1)
SOURCE_QUANTIFIERS: fixed epsilon
SOURCE_CONCLUSION: fixed t0,t1 in S, m>=0, K>0, infinite set of N in N(a) with t0,t1 in P_n(N), N>m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#choose-n, subsec3.3#select-points, subsec3.3#conjugate-identity, Sec6, lem:vanish, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#choose-n | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1458 | measure-preserving map F and A=S cap F^{-1}S depend only on Q
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469 | same selection with P_n(N) in place of P(N)
EDGE: subsec3.3#conjugate-identity | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1456-L1462 | conjugate identity depends only on the two-term Q
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | sets P_n(N) replace P(N)
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | supplies P_n not identically 0 and d1 d2 != 0
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469 | S and its properties
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta1_caseB
LEAN_NOTE: points chosen by ta1_pair_param (R-7)
NOTE: The premise d1 d2 != 0 for Q-polar is a case hypothesis here ('Q two-term'), discharged by the consumer: lem:vanish at sec4#proof-thmA, the case split at review:two-lines#r2 (edge subsec3.3#Q-polar -> sec2#relation is the n=1 discharge).

NODE: sec4#case3#boundary-estimate
KIND: step
TITLE: Case (3): corrected boundary-factor estimate with P_n
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1472
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1472
CONTRACT_ID: B.sec4.case3.boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N>m on the infinite set; t0,t1 in P_n(N)
SOURCE_QUANTIFIERS: N
SOURCE_CONCLUSION: ∣g(t0+N)∣∣g(t1-N+m-1)∣ >= C2∣g(t0-1)∣∣g(t1-1)∣/(K ∣∣P_n∣∣_inf^m ∣P_n(t0)∣) >0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#orbit-identities, subsec3.3#boundary-estimate, sec4#case3#points, Sec6, eq:ch6_relation
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#orbit-identities | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1469 | orbit identities with eq:ch6_relation
EDGE: subsec3.3#boundary-estimate | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1469 | same estimate of the m omitted boundary factors
EDGE: sec4#case3#points | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1469 | fixed points and constants
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1469 | ratio >=C2 for t0,t1 in P_n(N)
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1469 | relation iterated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_coreB
LEAN_NOTE: -
NOTE: -

NODE: sec4#case3
KIND: claim
TITLE: Case (3): a,b,v irrational, contradiction
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1451-L1453
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1451-L1473
CONTRACT_ID: B.sec4.case3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b,v irrational; dependence eq:ch6_relation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: contradiction with eq:L2decay
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#case3#boundary-estimate, sec4#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#case3#boundary-estimate | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1465-L1473 | fixed positive lower bound
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1470-L1473 | decay at t0,t1 in S
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1470-L1473 | contradiction along subsequence suffices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_caseB
LEAN_NOTE: -
NOTE: -

NODE: sec4#case4#R-ratio
KIND: step
TITLE: Case (4): apply Sec6 to R at frequency 2v, ratio bound eq:Qratio
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1493
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1493
CONTRACT_ID: B.sec4.case4.Rratio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a=p/q rational, v=ab and 2v positive irrational; R(t)=d1 e^{2 pi i (2v) t}+d2, ∣Q∣=∣R∣; epsilon<∣S∣/2
SOURCE_QUANTIFIERS: fixed epsilon; N in N(2v)
SOURCE_CONCLUSION: constant C_Q and sets Q(N) subset [0,1] measure >=1-epsilon with prod_{-N}^{-1}∣Q(t+j)∣ / prod_{1}^{N}∣Q(t+j)∣ <= C_Q for t in Q(N)
CONSTANT_SCOPE: C_Q depends on epsilon,2v,d1,d2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec6, lem:vanish, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1478-L1493 | applied with n=1, frequency 2v, polynomial R and t0=t1=t
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1478-L1480 | d1 d2 != 0 so R not identically 0
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1478-L1480 | N(2v) as defined for alpha=2v
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta2_l41_select
LEAN_NOTE: -
NOTE: Sec6 is stated for P_n with k in -n..n; R is a Laurent polynomial of this shape (k=0,1). Frequency a is replaced by 2v.

NODE: sec4#case4#select
KIND: step
TITLE: Case (4): reverse-Fatou/residue selection with sets Q(N_l)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503
CONTRACT_ID: B.sec4.case4.select
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a=p/q; sets Q(N) from R-ratio; epsilon<|S|/2
SOURCE_QUANTIFIERS: fixed epsilon
SOURCE_CONCLUSION: t0 in S, increasing N_l in N(2v) with t0 in Q(N_l), N_l=k_l q+r, r fixed, k_l->infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#case4#R-ratio, subsec3.2#select, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#case4#R-ratio | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503 | sets Q(N_l) of measure >=1-epsilon
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503 | same reverse-Fatou and residue-class selection
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503 | S of positive measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta2_l41_select
LEAN_NOTE: -
NOTE: -

NODE: sec4#case4#orbit
KIND: step
TITLE: Case (4): iterate modulus of eq:ch6_relation and multiply forward/backward identities
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1505-L1531
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1505-L1531
CONTRACT_ID: B.sec4.case4.orbit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t0 in S; N_l in N(2v)
SOURCE_QUANTIFIERS: l
SOURCE_CONCLUSION: ∣g(t0+N_l)∣∣g(t0-N_l-1)∣ = ∣g(t0-1)∣^2 prod_{-N_l}^{-1}∣P_n(t0+j)∣ / prod_0^{N_l}∣P_n(t0+j)∣ * prod_0^{N_l}∣Q(t0+j)∣ / prod_{-N_l}^{-1}∣Q(t0+j)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:ch6_relation, subsec3.2#orbit, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1505-L1519 | modulus iterated forward and backward
EDGE: subsec3.2#orbit | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1505-L1531 | same orbit iteration with P_n for P
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1505-L1519 | relation holds on S+Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta2_orbit_identity
LEAN_NOTE: -
NOTE: -

NODE: sec4#case4#P-cancel
KIND: step
TITLE: Case (4): P_n q-periodic, P-quotient equals D_r(t0)>0 independent of l
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1542
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1542
CONTRACT_ID: B.sec4.case4.Pcancel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a=p/q so P_n is q-periodic; N_l=k_l q+r
SOURCE_QUANTIFIERS: l
SOURCE_CONCLUSION: prod_{-N_l}^{-1}∣P_n(t0+j)∣ / prod_0^{N_l}∣P_n(t0+j)∣ = prod_{-r}^{-1}∣P_n∣ / prod_0^{r}∣P_n∣ =: D_r(t0)>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.2#block-cancel, sec4#case4#select, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.2#block-cancel | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1542 | same block cancellation with the roles of P and Q exchanged
EDGE: sec4#case4#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1542 | fixed residue r
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1542 | P_n nonvanishing on S+Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta2_prodQ41
LEAN_NOTE: -
NOTE: -

NODE: sec4#case4#Q-lower
KIND: step
TITLE: Case (4): Q-quotient bounded below by ∣Q(t0)∣/C_Q
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1543-L1558
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1543-L1558
CONTRACT_ID: B.sec4.case4.Qlower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t0 in Q(N_l); eq:Qratio
SOURCE_QUANTIFIERS: l
SOURCE_CONCLUSION: prod_{0}^{N_l}∣Q(t0+j)∣ / prod_{-N_l}^{-1}∣Q(t0+j)∣ >= ∣Q(t0)∣/C_Q
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#case4#R-ratio, sec4#case4#select
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#case4#R-ratio | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1543-L1558 | eq:Qratio at t=t0
EDGE: sec4#case4#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1543-L1548 | t0 in Q(N_l)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.ta2_prodQ41
LEAN_NOTE: -
NOTE: -

NODE: sec4#case4
KIND: claim
TITLE: Case (4): a rational, b irrational, contradiction
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1476
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1564
CONTRACT_ID: B.sec4.case4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a rational, b irrational; dependence eq:ch6_relation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: contradiction with eq:L2decay
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#case4#orbit, sec4#case4#P-cancel, sec4#case4#Q-lower, sec4#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#case4#orbit | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1546-L1558 | product identity
EDGE: sec4#case4#P-cancel | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1546-L1558 | P-quotient constant
EDGE: sec4#case4#Q-lower | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1546-L1558 | Q-quotient lower bound
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1559-L1564 | decay at t0 in S
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1559-L1564 | contradiction along subsequence suffices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.relNoSol_rational
LEAN_NOTE: covers alpha rational for both v cases (R-2)
NOTE: For n=1 this duplicates the residual case a rational of thm:32 (alternative to ext:okoudjou2019.thm6); not modeled as a route.

NODE: sec4#proof-thmA
KIND: claim
TITLE: Linear independence of G(g,Lambda_n) for all n>=1, ab!=0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1565-L1567
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1566
CONTRACT_ID: B.sec4.proofthmA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n>=1; a,b real, ab!=0; 0!=g in L^2(R); Lambda_n
SOURCE_QUANTIFIERS: forall n>=1, a,b, g
SOURCE_CONCLUSION: G(g,Lambda_n) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:lambdan, sec4#normalization, eq:ch6_relation, lem:vanish, sec4#good-set, sec4#case-split, sec4#case1, sec4#case2, sec4#case3, sec4#case4, rem:notuniform
ROUTES: -
ROUTE_FOR: -
EDGE: eq:lambdan | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1565-L1567 | family under consideration
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1398 | normalized notation with a,b>0
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1398 | hypothetical dependence
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1398-L1400 | P_n not identically 0 and d1 d2 != 0
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1409 | measurable S with recurrence, nonvanishing and decay
EDGE: sec4#case-split | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1565-L1567 | four cases exhaust a,b>0
EDGE: sec4#case1 | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1420 | case (1)
EDGE: sec4#case2 | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1422-L1449 | case (2)
EDGE: sec4#case3 | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1451-L1473 | case (3)
EDGE: sec4#case4 | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1564 | case (4)
EDGE: rem:notuniform | source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363 | Sec6 is applied to P_n with possibly vanishing coefficients and degree-dependent constants
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.relNoSol_of_parts
LEAN_NOTE: with thmA_of_relNoSol
NOTE: Statement is implicit (no printed theorem): the conclusion is printed at L1565-L1567 ("no nontrivial dependence exists for \hat\Lambda_n, and hence none exists for \Lambda_n"); hypotheses (n, a, b, Lambda_n) at eq:lambdan L1218-L1225.

NODE: sec4#subsystem
KIND: step
TITLE: Finite F subset Z: subsystem of Lambda_n for large n
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1573
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1573
CONTRACT_ID: B.sec4.subsystem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F finite nonempty subset Z; a,b real, ab!=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: G(g,{(0,k):k in F} cup {(a,b),(a,-b)}) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#proof-thmA, eq:lambdan
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#proof-thmA | source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1572 | independence of the system for Lambda_n, n with F subset {-n..n}
EDGE: eq:lambdan | source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1572 | containment in Lambda_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.thmA_of_relNoSol
LEAN_NOTE: finite F handled directly
NOTE: Subfamily of independent family is independent (standard).

NODE: sec4#shear
KIND: step
TITLE: Shear S_z and metaplectic covariance giving general (a,b1,b2)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1150-L1161
CONTRACT_ID: B.sec4.shear
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a != 0; b1 != b2 real; z=-(b1+b2)/(2a); S_z(x,y)=(x,y+zx)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: S_z fixes the line x=0 pointwise, maps {(a,b1),(a,b2)} to {(a,b),(a,-b)}, b=(b1-b2)/2 != 0; G(g,Lambda) independent iff G(U g,S_z Lambda) independent (metaplectic equivalence printed at L1150-L1161, invoked at L1580-L1581 as "Metaplectic covariance therefore gives")
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#subsystem, ext:groc2001.metaplectic
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#subsystem | source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1580 | independence for the sheared configuration
EDGE: ext:groc2001.metaplectic | source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1157-L1157 | citation site [Groc2001, Section 9.4] of the metaplectic unitary U_A; invoked at L1580-L1581 for independence transfer
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w11_core
LEAN_NOTE: no shear: phase kept in P
NOTE: -

NODE: review:two-lines
KIND: theorem
TITLE: Theorem A: two parallel lines with commensurable spacings
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:two-lines@L235-L243
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1586
CONTRACT_ID: paper.thmA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F subset Z finite nonempty; a != 0; b1,b2 real distinct; 0!=g in L^2(R); Lambda={(0,k):k in F} cup {(a,b1),(a,b2)}
SOURCE_QUANTIFIERS: forall F, a, b1, b2, g
SOURCE_CONCLUSION: G(g,Lambda) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmA.lean
FROZEN_DECL: HRTSym.thmA
FROZEN_ANCHOR_ID: ThmA_v1
FROZEN_ABI_SHA256: 535e2372ac76356d15e062f7605f39e6215a44657d422ebb12fddd33a2b8d208
DEPS: sec4#shear
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#shear | source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581 | reduces general (a,b1,b2) to the symmetric case and delivers the full statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thmA
LEAN_NOTE: sealed frozen anchor
NOTE: FROZEN anchor ThmA v1. Proof structure: Lambda_n result -> subsystem -> shear. Statement L235-243 belongs to slice C context; ownership here per brief.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: frozen hypothesis BesicovitchCompactSubsets (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: frozen hypothesis MarstrandSlicing (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.tfShift
LEAN_NOTE: sealed frozen anchor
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.extensionFailureSet
LEAN_NOTE: sealed frozen anchor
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-3/R-5/R-6: not used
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-5: not used
NOTE: SOURCE_GAP: asserted in the definition without proof; the direction 'dependent implies in V' needs three-point independence (not mentioned in the sentence).

NODE: sec5#tfshift-continuous
KIND: claim
TITLE: lambda -> pi(lambda)g is continuous R^2 -> L2(R)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#continuity@L1636-L1637
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#continuity@L1636-L1637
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.continuous_tfShift_apply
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.Provider.thmC_isCompact
LEAN_NOTE: closedness proved inline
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.Provider.thmC_isCompact
LEAN_NOTE: R-3, uses s3_tendsto_stft_cocompact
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.Provider.thmC_isCompact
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s5_four_dependent
LEAN_NOTE: stated for four points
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.tfShift_add
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted without computation (M_b T_a relations).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.s5_lineCondC1
LEAN_NOTE: R-4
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.s5_lineCondC2
LEAN_NOTE: R-4
NOTE: Four distinct points arranged in pairs on two parallel lines are extracted from two parallel lines each with at least two points of E (routine).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thmC_isCompact
LEAN_NOTE: sealed frozen anchor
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.s4_finite_slice
LEAN_NOTE: s4_finite_slice proves finiteness of the slice, not the bound 3
NOTE: -

NODE: review:extensions.null#tonelli
KIND: step
TITLE: Tonelli: Lebesgue measure of E equals the integral of the Lebesgue measure of vertical fibres, which is 0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701
CONTRACT_ID: paper.thmC.null.tonelli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: volume(E)=integral over x of volume(E_x) dx = 0 (E_x finite hence Lebesgue-null; P L1700 writes |E|=int|E_x|dx with |E_x| the 1-D Lebesgue measure)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.null#fibre-bound
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.null#fibre-bound | source/arxiv-2607.26878v2-Revision.tex#null-tonelli@L1698-L1701 | countable (finite) fibres have measure zero; Tonelli on the Borel set E
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.measure_zero_of_C1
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thmC_measure_zero
LEAN_NOTE: sealed frozen anchor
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
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dimH_le_one_of_C1
LEAN_NOTE: step inside the proof
NOTE: Textbook: t<dimH implies H^t=infinity. SOURCE_GAP (minor): t<=2 (needed for frozen Marstrand form) follows from dimH(E)<=2 in the plane; not stated. Uses only dimH E>1, dimH E<=2 and H^t=infinity below dimH (textbook: t<dimH implies H^t=infinity); compactness is first invoked at review:extensions.dimH#besicovitch (L1707-L1708).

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
DEPS: review:extensions.dimH#choose-t, ext:besicovitch1952, prop:Ebasic.i
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.dimH#choose-t | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1709 | supplies t with H^t(E)=infinity and E compact
EDGE: ext:besicovitch1952 | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1708-L1709 | cited theorem applied to E
EDGE: prop:Ebasic.i | source/arxiv-2607.26878v2-Revision.tex#dimH-bes@L1707-L1708 | Since E is compact is the hypothesis of Besicovitch theorem (frozen hBes requires IsCompact K)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRTSym.dimH_le_one_of_C1
LEAN_NOTE: relative to Besicovitch and Marstrand (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRTSym.dimH_le_one_of_C1
LEAN_NOTE: relative to Besicovitch and Marstrand (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRTSym.dimH_le_one_of_C1
LEAN_NOTE: relative to Besicovitch and Marstrand (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRTSym.thmC_dimH_le_one_of_marstrand
LEAN_NOTE: sealed anchor; Besicovitch and Marstrand are frozen hypotheses (S-3)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.isTotallyDisconnected_of_C1_C2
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s4_compact_preconnected_subsingleton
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
DEPS: review:extensions.totally-disconnected#projection, prop:Econstraints.C2
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#projection | source/arxiv-2607.26878v2-Revision.tex#td-graph@L1731-L1738 | surjectivity of p onto J inside p(C)
EDGE: prop:Econstraints.C2 | source/arxiv-2607.26878v2-Revision.tex#td-graph@L1729-L1731 | at most one vertical fibre has two or more points; J avoids its abscissa
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s4_no_compact_strip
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s4_two_crossings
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
DEPS: review:extensions.totally-disconnected#chord-ivt, prop:Econstraints.C2, review:extensions.totally-disconnected#graph
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.totally-disconnected#chord-ivt | source/arxiv-2607.26878v2-Revision.tex#td-chords@L1754-L1760 | supplies the two chords: points at s,t on y=mx+h(s), points at x1,x2 on y=mx+c, c different from h(s)
EDGE: prop:Econstraints.C2 | source/arxiv-2607.26878v2-Revision.tex#td-chords@L1760-L1761 | two distinct lines of slope m each contain two points of E
EDGE: review:extensions.totally-disconnected#graph | source/arxiv-2607.26878v2-Revision.tex#td-chords@L1754-L1760 | the four chord endpoints lie on C_J which is a subset of E, as established by the graph step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s4_no_continuous_graph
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thmC_totallyDisconnected
LEAN_NOTE: sealed frozen anchor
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w8_measurableSet_dependenceSet
LEAN_NOTE: closedness via the Gram determinant inside the measurability proof; slices: w8_isClosed_slice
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-5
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-5
NOTE: Uses Gram determinant zero iff dependent (textbook). SOURCE_GAP: P L1775-L1781 treats mu_4 ranging over all of R^2, including mu_4 in {mu_1,mu_2,mu_3}. For such mu_4 the Gram determinant of the indexed 4-tuple vanishes (repeated vector) and mu_4 is in E by Lambda_3 subset E (def:E#fourth-points first clause), but the iff of def:E#fourth-points is only for lambda not in Lambda_3. The Gram criterion is for the indexed family, not for the SET G(g,.). Not written out in the source.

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
DEPS: review:extensions.ae-independent#gram-closed, review:extensions.ae-independent#repeated-null, review:extensions.ae-independent#fibre-identity, review:extensions.null
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.ae-independent#gram-closed | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1783 | measurability of D_g for Tonelli
EDGE: review:extensions.ae-independent#repeated-null | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1774-L1786 | null set of triples contributes nothing to the integral
EDGE: review:extensions.ae-independent#fibre-identity | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1782-L1786 | fibres are E-sets for non-repeated triples
EDGE: review:extensions.null | source/arxiv-2607.26878v2-Revision.tex#ae-tonelli@L1781-L1782 | fibres have Lebesgue measure zero by the first part of the proof (the Theorem C(2) conclusion for arbitrary Lambda_3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.w8_measure_zero_pi_of_sections
LEAN_NOTE: R-5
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
SOURCE_CONCLUSION: the indexed family (pi(mu_i)g)_{i=1..4} is linearly independent for Lebesgue-a.e. mu in (R^2)^4 (hence mu_i distinct); the exceptional set may depend on g (frozen form: Fin 4 -> R x R; printed statement says G(g,Lambda))
CONSTANT_SCOPE: none
FROZEN_FILE: HRTSym/Frozen/ThmCAeLinearIndependent.lean
FROZEN_DECL: HRTSym.thmC_ae_linearIndependent
FROZEN_ANCHOR_ID: ThmCAeLinearIndependent_v1
FROZEN_ABI_SHA256: 8e571c10d011cda0a63f1e984967d90145a676a6b431311b9bfbfab6383d0bc5
DEPS: review:extensions.ae-independent#tonelli, review:extensions.ae-independent#gram-closed
ROUTES: -
ROUTE_FOR: -
EDGE: review:extensions.ae-independent#tonelli | source/arxiv-2607.26878v2-Revision.tex#ae@L1782-L1788 | volume of D_g zero; complement is independent configurations via Gram criterion
EDGE: review:extensions.ae-independent#gram-closed | source/arxiv-2607.26878v2-Revision.tex#ae@L1772-L1773 | the complement of D_g consists of independent tuples by the Gram criterion ('D_g records linear dependence'); invoked at the conclusion, not only for measurability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.thmC_ae_linearIndependent
LEAN_NOTE: sealed frozen anchor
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.linearIndependent_tfShift_translate
LEAN_NOTE: -
NOTE: Source states it as a one-line fact; cocycle relation from Prop 5.2 proof. SOURCE_GAP (minor): not proved at the site. SOURCE_GAP: P L320-L321 does not cite Prop 5.2 or its cocycle remark (L1642-L1643); the edge to prop:Ebasic.iii#cocycle is inferred, not source-invoked. Kept because it is the only place the unimodular-multiple fact is written (alternative: DEPS sec1#tfshift with the same gap). Forward reference: the Introduction uses Section 5 material.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dilation_tfShift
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dilation_preserves_real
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.corCounterexampleConfig_of_corB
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.corCounterexampleConfig
LEAN_NOTE: sealed frozen anchor
NOTE: Owned by slice C; review:real is owned by slice B. Statement is not printed as a labeled result; the Lean frozen anchor records it as Cor (ruling D-2).

NODE: ext:niven1966
KIND: external
TITLE: Niven-Zuckerman: basic continued-fraction facts (DZ ref [7])
STATEMENT_SOURCE: external:niven1966#continued-fractions
PROOF_SOURCE: -
CONTRACT_ID: ext.niven1966
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: standard facts: convergents p_k/N_k, p_i=a_i p_{i-1}+p_{i-2}, N_i=a_i N_{i-1}+N_{i-2}, N_k<=N_{k+1}, gcd(p_k,N_k)=1, abs(alpha-p_k/N_k)<=1/(N_k N_{k+1}), relation (2), convergent approximation abs(x-c_l/M_l)<=1/(M_l M_{l+1}), reciprocal convergents shift index by one; for EVERY finite or infinite regular continued fraction the convergent numerators/denominators satisfy h_m=a_m h_{m-1}+h_{m-2} (used for the reversed CF in eq12/eq13); gcd(h_m,q_m)=1 for every convergent; index conventions a_0=0 (alpha in (0,1)), N_0=1, N_1=a_1, N_{-1}=0, and the l-th convergent of p^{-1}/N is c_{l-1}/M_{l-1} (DZ L570); N_k<=N_{k+1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_convergent_recurrence
LEAN_NOTE: facts proved from Mathlib (also dz_convergent_approx, dz_convergent_determinant)
NOTE: DZ cite [7] 'for details' (L151) and 'See [7]' (near L553). Reference list entry [7] is on PDF page index 8 (omitted from the txt extraction). Used for the standard facts listed; the exact statements used are named in each consuming step. Reference [7] = Niven-Zuckerman 1966 (txt L1121). Review slice-review-D: statement extended with the facts consumers actually use.

NODE: dz:eq1
KIND: display
TITLE: Display (1): convergent approximation
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq1@L131-L146
PROOF_SOURCE: -
CONTRACT_ID: dz.eq1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (0,1) irrational; p_k/N_k kth convergent
SOURCE_QUANTIFIERS: k in N
SOURCE_CONCLUSION: abs(alpha-p_k/N_k)<=1/(N_k N_{k+1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#eq1@L131-L151 | DZ state (1) as a standard continued-fraction fact with reference [7]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_convergent_approx
LEAN_NOTE: -
NOTE: Cited standard fact; no proof in DZ. Convention: DZ index convergents from k with N_0=1, N_1=a_1 (L552-L556 region), p_k/N_k = kth convergent.

NODE: dz:eq2
KIND: display
TITLE: Display (2): determinant identity
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq2@L147-L150
PROOF_SOURCE: -
CONTRACT_ID: dz.eq2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: same as (1)
SOURCE_QUANTIFIERS: k in N (printed without range; the indices k-1 force k>=1, implicit)
SOURCE_CONCLUSION: p_k N_{k-1} - p_{k-1} N_k = (-1)^(k-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#eq2@L147-L151 | DZ state (2) as standard with reference [7]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_convergent_determinant
LEAN_NOTE: -
NOTE: Cited standard fact.

NODE: dz:eq3
KIND: claim
TITLE: Existence of infinite E and constant D with (3)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq3@L152-L160
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq3@L152-L160
CONTRACT_ID: dz.eq3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational with convergent denominators N_k; N_k<=N_{k+1}
SOURCE_QUANTIFIERS: exists infinite E subset N and D=D(alpha), for all k in E
SOURCE_CONCLUSION: N_k/N_{k+1} <= D * min_{j<=k} N_j/N_{j+1}
CONSTANT_SCOPE: D depends only on alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#eq3@L152-L153 | uses N_k<=N_{k+1} so ratios r_j=N_j/N_{j+1} lie in (0,1]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.exists_infinite_E
LEAN_NOTE: -
NOTE: SOURCE_GAP: DZ assert existence after the words 'Since N_k <= N_{k+1}' with no argument. Needs a dichotomy on r_j=N_j/N_{j+1} in (0,1]: if inf r_j>0 take E=N, D=1/inf; if inf r_j=0 it is not attained so there are infinitely many strict running minima, take those with D=1. NOT consumed by the proof of dz:prop2.1 (the frozen statement takes E, D with (3) as hypotheses); it is consumed by P sec2#cf-setup (slice A) - slice A should list it in DEPS. j ranges to k in print (j<=k) while the frozen anchor uses j from 1; the printed display has no lower limit (take j>=1).

NODE: dz:Mk
KIND: definition
TITLE: Definition M_k := 1/(N_k^2 abs(alpha-p_k/N_k)); M_k>=1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#def-Mk@L161-L162
PROOF_SOURCE: -
CONTRACT_ID: dz.Mk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational
SOURCE_QUANTIFIERS: k in N
SOURCE_CONCLUSION: 1/M_k = N_k^2 abs(alpha-p_k/N_k); M_k>=1 for each k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#def-Mk@L161-L162 | M_k>=1 'of course' follows from (1) and N_{k+1}>=N_k
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#def-Mk@L161-L162 | M_k>=1 needs N_k<=N_{k+1} in addition to (1); that monotonicity is a standard fact not a consequence of dz:eq1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_scale_ge_one
LEAN_NOTE: M_k written inline
NOTE: SOURCE_GAP (minor): 'Of course M_k>=1' is unproved; follows from (1) with N_{k+1}>=N_k. Also the proof consumes M>=N_{k+1}/N_k (from (1)), which DZ never state (used implicitly in a_i<=DM).

NODE: dz:prop2.1#coprime-perm
KIND: step
TITLE: gcd(p,N)=1: n -> np mod N permutes residues mod N
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#coprime-perm@L203-L230
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#coprime-perm@L203-L230
CONTRACT_ID: dz.prop21.coprime-perm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p_k N_{k-1}-p_{k-1}N_k=(-1)^(k-1)
SOURCE_QUANTIFIERS: fixed k
SOURCE_CONCLUSION: gcd(p_k,N_k)=1 so {np/N : 1<=n<=N} equals {j/N : 0<=j<N} mod 1, all N points distinct
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq2
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq2 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L203-L230 | gcd(p_k,N_k)=1 and p^-1 mod N exist from the determinant identity (2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_grid_sep_perm
LEAN_NOTE: -
NOTE: SOURCE_GAP: DZ use the first equality of the display (replacing e(np/N) by e(n/N)) and later distinctness of the points {np/N}, never stating coprimality of p_k and N_k (immediate from (2)). Written for any k, not only odd.

NODE: dz:prop2.1#roots-of-unity
KIND: step
TITLE: Identity: prod_{n<=N} abs(e(x)-e(np/N)) = abs(e(Nx)-1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#roots-of-unity@L197-L230
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#roots-of-unity@L197-L230
CONTRACT_ID: dz.prop21.roots-of-unity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: prod_{n=1}^N abs(e(x)-e(np/N)) = prod_{n=1}^N abs(e(x)-e(n/N)) = abs(e(Nx)-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L221-L230 | reindexing n->np mod N turns the product over e(np/N) into the product over all Nth roots of unity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_root_product
LEAN_NOTE: -
NOTE: NOTE: polynomial factorization X^N-1 = prod_j (X-e(j/N)) is a standard one-line fact (EXTERNAL_POLICY), evaluated at X=e(x) in absolute value.

NODE: dz:prop2.1#root-product-size
KIND: step
TITLE: abs(e(Nx)-1) ~_delta 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#root-product-size@L221-L230
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#root-product-size@L221-L230
CONTRACT_ID: dz.prop21.root-product-size
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: c_delta <= abs(e(Nx)-1) <= 2 with c_delta>0 depending only on delta
CONSTANT_SCOPE: c_delta depends only on delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#roots-of-unity
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#roots-of-unity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L221-L230 | the benchmark product equals abs(e(Nx)-1), whose size is then estimated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_benchmark
LEAN_NOTE: -
NOTE: SOURCE_GAP: '~_delta 1' asserted with no proof. Lower bound: abs(e(z)-1)>=4*dist(z,Z) and dist(Nx,Z)=N*dist(x,(1/N)Z)>=delta by the third clause of (4) (n/N, 1<=n<=N, covers all residues).

NODE: dz:prop2.1#ineq6
KIND: step
TITLE: (6): abs(n alpha - np/N) <= 1/N for 1<=n<=N
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ineq6@L231-L244
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ineq6@L231-L244
CONTRACT_ID: dz.prop21.ineq6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: n in {1..N}
SOURCE_CONCLUSION: for 1<=n<=N: abs(n alpha - n p/N) <= 1/N
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L231-L244 | multiply (1) by n<=N and use N_{k+1}>=N_k
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L231-L244 | N_{k+1}>=N_k is used and is not a consequence of (1) alone
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_ineq6
LEAN_NOTE: not used by the final assembly
NOTE: SOURCE_GAP (minor): needs N_{k+1}>=N_k, not stated here. Gives n*abs(alpha-p/N)<=N/(N N_{k+1})<=1/N.

NODE: dz:prop2.1#window
KIND: step
TITLE: Choice of the indices n_1..n_200 near x (and the small-N regime)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258
CONTRACT_ID: dz.prop21.window
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: x as in (4); N>100
SOURCE_CONCLUSION: printed claim (L245-L248): let 1<=n_1,...,n_200<=N be such that dist(x-n_i p/N,Z)<=100/N (no distinctness and no exhaustiveness printed)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L245-L258 | points np/N mod 1 are distinct grid points j/N, so counting grid points in a window of length 200/N bounds the number of n_i
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_near_part
LEAN_NOTE: near set is offsets |j|<=100
NOTE: SOURCE_GAP (substantive): distinctness of the n_i and exhaustiveness (every n not among the n_i has dist(x-np/N,Z)>100/N; used at ratio-identity L300, A, harmonic-sum, zn-square-sum) are not printed. For N>=200 the closed window of length 200/N has exactly 200 grid points j/N since Nx is not an integer (third clause of (4), delta>0), and for N=200 these are 200 distinct residues. The failure regime is 100<N<200 (NOT N<=200): there the window exceeds a full period, only N<200 distinct indices exist, 200 distinct n_i do not; repetitions would double count the later product over n!=n_i. Benign: for N<200 all n are near indices and (7) holds with N factors (constants depend on delta); see dz:prop2.1#small-N.

NODE: dz:prop2.1#small-N
KIND: step
TITLE: Regime 100<N<200: all n are near indices; no 200 distinct n_i exist
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258
CONTRACT_ID: dz.prop21.small-N
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 with 100<N<200
SOURCE_QUANTIFIERS: fixed k, delta, x
SOURCE_CONCLUSION: every n in [1,N] has dist(x-np/N,Z)<=100/N (window length 200/N>1); the near group is all N indices, A and the group {n not n_i, dist>=delta} are empty; prod_{n<=N}abs(e(x)-e(alpha n))/abs(e(Nx)-1) is between c_delta^N and C_delta^N with N<200, constants depending on delta
CONSTANT_SCOPE: delta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#root-product-size, dz:prop2.1#coprime-perm
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267 | same per-factor perturbation estimate as (7), now for N<200 factors
EDGE: dz:prop2.1#root-product-size | source/demeter-zaharescu-2012-jmaa.extracted.txt#proof-prop2.1@L221-L230 | benchmark product
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258 | the permutation n -> np mod N transfers hypothesis (4) to np/N
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-D
REVIEWER: global-review-1
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_small_N
LEAN_NOTE: not used by the final assembly
NOTE: SOURCE_GAP (substantive): not in print; the anchor hypotheses (N_k>100 only) require it. N=200 and N>200 give exactly 200 distinct n_i, so only 101<=N<=199 is concerned. Proposed by slice-review-D. global-review-1: dependencies corrected and node accepted.

NODE: dz:prop2.1#est7
KIND: step
TITLE: (7): the 200 near factors have product ratio between delta^3 and delta^-1 up to constants
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267
CONTRACT_ID: dz.prop21.est7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: printed (7), L259-L267, universal implicit constants: delta^3 <~ prod_{i=1}^{200} abs(e(x)-e(alpha n_i))/abs(e(x)-e(n_i p/N)) <~ delta^{-1}
CONSTANT_SCOPE: delta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | abs(alpha n_i - n_i p/N)<=1/N bounds the perturbation of e(alpha n_i) against e(n_i p/N)
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | n_i are the near indices; number of factors is 200
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_near_part
LEAN_NOTE: 201 near factors with exponent 201 in delta, weaker than the printed delta^3 and delta^-1; enough for comparability
NOTE: SOURCE_GAP: the printed exponents are unjustified: factor-by-factor bounds (each factor >= c*delta and <= C/delta via the second and third clauses of (4); perturbation <=2pi/N) give c^200 delta^{+-200}-type bounds, NOT delta^3 and delta^-1; to get the printed exponents one would also have to count that only O(1) of the 200 factors can be near the critical scale (alpha n_i = n_i p/N + O(1/N) and the n_i p/N are 1/N-separated). Only the weaker form consumed by the assembly is used: constants c<=C depending on delta, c <= product ratio <= C. The final claim ~_delta 1 is unaffected.

NODE: dz:prop2.1#ratio-identity
KIND: step
TITLE: Ratio identity abs(1 + z_n) and bound abs(z_n)<=10/(N dist(x-np/N)) <1/2 for n not in I
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ratio-identity@L268-L316
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ratio-identity@L268-L316
CONTRACT_ID: dz.prop21.ratio-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for n in [1,N]: abs(e(x)-e(alpha n))/abs(e(x)-e(np/N)) = abs(1+z_n) with z_n=(1-e(alpha n-np/N))/(e(x-np/N)-1); for n not equal n_i: abs(z_n)<=10/(N*dist(x-np/N,Z))<1/2
CONSTANT_SCOPE: absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L300-L316 | numerator abs(1-e(alpha n-np/N))<=2pi/N from (6)
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L300-L316 | n not equal n_i means dist(x-np/N,Z)>100/N so denominator abs(e(y)-1)>=4*dist(y,Z) is not small
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_ratio_eq
LEAN_NOTE: with dz_z_bound
NOTE: Algebra e(alpha n)=e(np/N)e(alpha n-np/N) is routine. SOURCE_GAP (minor): constants 10 and 1/2 are not derived (abs(1-e(s))<=2pi*abs(s), abs(e(y)-1)>=4 dist(y,Z)). The strict '<1/2' holds because dist>100/N gives 10/(N dist)<1/10; for the sub-case dist>=delta only.

NODE: dz:prop2.1#harmonic-sum
KIND: step
TITLE: Sum_{n not n_i, dist>=delta} 1/(N dist(x-np/N,Z)) <~ log(1/delta)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#harmonic-sum@L317-L355
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#harmonic-sum@L317-L355
CONTRACT_ID: dz.prop21.harmonic-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum over n in [1,N], n not in {n_i}, dist(x-np/N,Z)>=delta of 1/(N*dist(x-np/N,Z)) <= C*log(1/delta)
CONSTANT_SCOPE: absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L355 | the points np/N mod 1 are N distinct grid points, so at most two lie in each interval of length 1/N at a given distance from x
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L355 | excluded n_i leave only distances >=100/N from x
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_far_part
LEAN_NOTE: far set is |j|>N/10
NOTE: SOURCE_GAP (minor): the grouping by i with dist in [i/N,(i+1)/N), at most 2 points per shell, and the bound by sum_{N delta<=i<=N} 1/i <~ log(1/delta) are displayed, not proved.

NODE: dz:prop2.1#est8
KIND: step
TITLE: (8): product over n not n_i, dist>=delta of abs(1+z_n) ~_delta 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est8@L317-L356
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est8@L317-L356
CONTRACT_ID: dz.prop21.est8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: exist c<=C depending on delta: c <= prod_{n not n_i, dist(x-np/N,Z)>=delta} abs(1+z_n) <= C
CONSTANT_SCOPE: delta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ratio-identity, dz:prop2.1#harmonic-sum
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ratio-identity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | abs(1+z_n) factors with abs(z_n)<1/2
EDGE: dz:prop2.1#harmonic-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | sum of abs(z_n) bounded by 10*C*log(1/delta), exponentiated via 1+t<=e^t (upper) and e^{-10t}<=1-t, 0<t<1/2 (lower)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_far_part
LEAN_NOTE: -
NOTE: Uses elementary inequalities named in the text (1+x<=e^x on (0,1); e^{-10x}<=1-x on (0,1/2)) - not separate nodes.

NODE: dz:prop2.1#eq9
KIND: step
TITLE: (9): 1/2 <= abs(e(z)-1)/(2 pi abs(z)) < 2 for real abs(z)<1/10
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq9@L357-L376
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq9@L357-L376
CONTRACT_ID: dz.prop21.eq9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z real, abs(z)<1/10
SOURCE_QUANTIFIERS: z
SOURCE_CONCLUSION: for real z with 0<abs(z)<1/10: 1/2 <= abs(e(z)-1)/(2 pi abs(z)) < 2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_ineq9
LEAN_NOTE: z nonzero added; not used by the final assembly
NOTE: SOURCE_GAP (minor): 'Using the fact that' - elementary sine bounds (2 sin(pi z)/(2 pi z) between sin-based bounds), no proof.

NODE: dz:prop2.1#A-small
KIND: step
TITLE: Set A and abs(z_n)<1/10 for n in A
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#A-small@L357-L395
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#A-small@L357-L395
CONTRACT_ID: dz.prop21.A-small
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: A={n in [1,N]: n not in {n_i}, dist(x-np/N,Z)<delta}; for n in A: abs(z_n)<1/10
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#eq9, dz:prop2.1#ratio-identity, dz:Mk, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#eq9 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L377-L395 | (9) bounds numerator abs(1-e(alpha n-np/N)) above and denominator abs(e(x-np/N)-1) below
EDGE: dz:prop2.1#ratio-identity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L377-L395 | z_n is the ratio from the identity
EDGE: dz:Mk | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L377-L395 | abs(alpha n-np/N)=n abs(alpha-p/N)=n/(N^2 M)
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L377-L395 | n in A is not an n_i so dist>100/N
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_z_offset
LEAN_NOTE: middle offsets replace the set A
NOTE: SOURCE_GAP (minor): displayed numerics '2n/(N^2 M) / (100/(2N)) < 1/10' do not follow literally from (9) (numerator should carry 2*2pi, denominator pi*100/N); the final inequality <1/10 still holds (about 4n/(100 N M)<=1/25). Also A is empty unless N delta>100.

NODE: dz:prop2.1#A-empty
KIND: step
TITLE: If N delta<=100 then A is empty and (11)/Taylor sums vanish
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574
CONTRACT_ID: dz.prop21.A-empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1
SOURCE_QUANTIFIERS: fixed k, delta, x
SOURCE_CONCLUSION: A={n!=n_i: dist(x-np/N,Z)<delta} requires 100/N<dist<delta, hence is empty when N delta<=100; also, when N delta>100 but M_1^{3/2}>=N delta, the near range of near-rewrite is empty (l0 base case M_0:=1) and far-part alone gives (11)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#window, dz:prop2.1#A-small, dz:prop2.1#ai-bound
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | n not n_i means dist>100/N
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | definition of A
EDGE: dz:prop2.1#ai-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | M_1=a_k <= D*M needed for the second clause (base case l0, M_0:=1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-D
REVIEWER: global-review-1
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: offset decomposition has no emptiness case
NOTE: SOURCE_GAP (substantive): print never treats these cases; choose-l0, eq11, exp-sum-bounded, assembly should depend on it. Proposed by slice-review-D. global-review-1: dependencies corrected and node accepted.

NODE: dz:prop2.1#log-elem
KIND: step
TITLE: Elementary: for complex abs(z)<1/10, e^{-O(abs(z)^2)} <= abs((1+z)/e^z) <= e^{O(abs(z)^2)}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#log-elem@L396-L412
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#log-elem@L396-L412
CONTRACT_ID: dz.prop21.log-elem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z complex, abs(z)<1/10
SOURCE_QUANTIFIERS: z
SOURCE_CONCLUSION: exists absolute C: for complex abs(z)<1/10: exp(-C abs(z)^2) <= abs((1+z)/exp(z)) <= exp(C abs(z)^2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_factor_exp
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'It is easy to check' (Taylor of log(1+z)-z for abs(z)<1/10), no proof.

NODE: dz:prop2.1#zn-bound
KIND: step
TITLE: For n in A: abs(z_n)<=4n/(M N^2 dist(x-np/N,Z)) <~ 1/(N dist(x-np/N,Z))
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#zn-bound@L413-L428
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#zn-bound@L413-L428
CONTRACT_ID: dz.prop21.zn-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for n in A: abs(z_n)<=4n/(M N^2 dist(x-np/N,Z)) <= C/(N dist(x-np/N,Z))
CONSTANT_SCOPE: absolute (4n/(M N^2 dist)<=4/(N dist) uses only n<=N, M>=1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#eq9, dz:Mk, dz:prop2.1#A-small
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#eq9 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L413-L428 | (9) upper bound on numerator and lower bound on denominator
EDGE: dz:Mk | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L413-L428 | abs(alpha n-np/N)=n/(N^2 M) and M>=1, n<=N
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L413-L428 | abs(z_n)<1/10 setting and z_n definition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_z_offset
LEAN_NOTE: -
NOTE: -

NODE: dz:prop2.1#zn-square-sum
KIND: step
TITLE: Sum_{n in A} abs(z_n)^2 <~ 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#zn-square-sum@L429-L438
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#zn-square-sum@L429-L438
CONTRACT_ID: dz.prop21.zn-square-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum_{n in A} abs(z_n)^2 <= C
CONSTANT_SCOPE: absolute (shells i>=100, at most 2 grid points per shell)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#zn-bound, dz:prop2.1#coprime-perm, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#zn-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L429-L438 | insert abs(z_n)<=C/(N dist) and square
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L429-L438 | points np/N distinct so at most 2 per shell of width 1/N
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L429-L438 | all points of A are at distance >=100/N from x so shell index i>=100
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_sq_sum
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): 'at distance at least 100/N' and the sum (1/N^2) sum N^2/i^2 <~ 1 stated, not computed.

NODE: dz:prop2.1#A-product-exp
KIND: step
TITLE: prod_{n in A} abs(1+z_n) ~ abs(exp(sum_{n in A} z_n))
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#A-product-exp@L439-L468
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#A-product-exp@L439-L468
CONTRACT_ID: dz.prop21.A-product-exp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: exist c<=C absolute: c*abs(exp(sum_{n in A} z_n)) <= prod_{n in A} abs(1+z_n) <= C*abs(exp(sum_{n in A} z_n))
CONSTANT_SCOPE: C absolute (via the absolute constants in log-elem and zn-square-sum)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#log-elem, dz:prop2.1#zn-square-sum, dz:prop2.1#A-small, dz:prop2.1#ratio-identity
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#log-elem | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | apply the two-sided bound to each z_n and multiply
EDGE: dz:prop2.1#zn-square-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | total exponent error sum abs(z_n)^2 is O(1)
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | hypothesis abs(z_n)<1/10
EDGE: dz:prop2.1#ratio-identity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | z_n and the identity ratio=abs(1+z_n) for n in A are defined there
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_product_exp
LEAN_NOTE: -
NOTE: -

NODE: dz:prop2.1#t-and-eq10
KIND: step
TITLE: t := N^2(alpha-p/N) with M abs(t)=1; (10): abs(x-{np/N})<1/2 for n in A
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#t-and-eq10@L469-L483
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#t-and-eq10@L469-L483
CONTRACT_ID: dz.prop21.t-and-eq10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in A; x in [0,1] with dist(x,Z)>=delta
SOURCE_QUANTIFIERS: n in A
SOURCE_CONCLUSION: t=N^2(alpha-p/N) real, M*abs(t)=1; for n in A: abs(x-{np/N})<1/2 (in fact <delta)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:Mk
ROUTES: -
ROUTE_FOR: -
EDGE: dz:Mk | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L469-L483 | M abs(t)=1 is the definition of M_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_taylor_term
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): (10) is justified in print only by 'since dist(x,Z)>=delta': needs x in [delta,1-delta] (x in [0,1]) and dist(x-np/N,Z)<delta to rule out the wrap-around, giving real abs(x-{np/N})<delta<1/2.

NODE: dz:prop2.1#taylor
KIND: step
TITLE: Taylor step: sum_{n in A} z_n = -sum_{n in A} t n/(N^2 (x-{np/N})) + O(1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#taylor@L484-L510
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#taylor@L484-L510
CONTRACT_ID: dz.prop21.taylor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum_{n in A} z_n = -sum_{n in A} t*n/(N^2*(x-{np/N})) + R with abs(R)<=C
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#t-and-eq10, dz:prop2.1#A-small, dz:prop2.1#coprime-perm, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#t-and-eq10 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | real y=x-{np/N} with abs(y)<1/2 and s=alpha n-np/N=n t/N^2
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | z_n expressed via 1-e(s) and e(y)-1
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | distinct points at distance >=100/N make the error sum finite
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | y>=100/N in absolute value
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_taylor_term
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive bookkeeping): the expansions 1-e(s)=-2 pi i s+O(s^2) and 1/(e(y)-1)=1/(2 pi i y)+O(1) are used, but the accumulated error sum_{n in A}(abs(s)+s^2/abs(y))=O(1) is not computed (abs(s)<=1/(N M)<=1/N, abs(y)>=100/N, points distinct) and the 2 pi i factors cancel silently.

NODE: dz:prop2.1#reindex
KIND: step
TITLE: Rewrite: sum_{n in A} t n/(N^2(x-{np/N})) = t sum_{n in range} (n*/N)/(Nx-n), n*:=p^-1 n mod N
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#reindex@L511-L549
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#reindex@L511-L549
CONTRACT_ID: dz.prop21.reindex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum_{n in A} t n/(N^2 (x-{np/N})) = t * sum_{n=1, delta>=abs(x-n/N)>=100/N}^{N} (n*/N)/(N x - n) with n*:=p^{-1} n mod N
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm, dz:prop2.1#taylor, dz:prop2.1#t-and-eq10
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | substitute m=np mod N (bijection), so {np/N}=m/N and original n equals m*=p^-1 m mod N
EDGE: dz:prop2.1#taylor | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | rewrites the main term produced by the Taylor step
EDGE: dz:prop2.1#t-and-eq10 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | t is defined there and the statement is expressed in t
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_reindex
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): index range conventions ('delta >= abs(x-n/N) >= 100/N' with closed endpoints and real distance, versus A defined with strict dist<delta and n not n_i; residue 0 versus N; n* in 1..N) are not reconciled; boundary terms are O(1) in the later normalization. Uses (10) to replace dist by abs. Review slice-review-D: the residue 0 versus N worry does not arise (abs(x-m/N)<delta and x in [delta,1-delta] force 0<m<N); only the closed range <=delta in (11) versus strict <delta in A is real and costs at most 2 terms.

NODE: dz:prop2.1#pinv
KIND: step
TITLE: k odd: p^-1 = N_{k-1} mod N
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#pinv@L551-L551
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#pinv@L551-L551
CONTRACT_ID: dz.prop21.pinv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k odd
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for odd k: p_k N_{k-1} = 1 mod N_k, i.e. inverse of p modulo N is N_{k-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq2
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq2 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L551-L551 | (2) with (-1)^(k-1)=1 for odd k gives p_k N_{k-1} - p_{k-1} N_k = 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_odd_bezout
LEAN_NOTE: -
NOTE: -

NODE: dz:prop2.1#ai-bound
KIND: step
TITLE: a_i <~ D M for all i<=k+1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ai-bound@L552-L558
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#ai-bound@L552-L558
CONTRACT_ID: dz.prop21.ai-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in E; E, D satisfy (3)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for 1<=i<=k+1: a_i <= C*D*M
CONSTANT_SCOPE: depends on D and on alpha (a_1=floor(1/alpha)); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, dz:Mk, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L552-L558 | (1) gives M >= N_{k+1}/N_k
EDGE: dz:Mk | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L552-L558 | M=M_k definition
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L552-L558 | a_i<=N_i/N_{i-1} uses N_i=a_i N_{i-1}+N_{i-2} (See [7], L553)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_scale_partial_quotient
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'Due to (3) we have a_i <~ DM' is not derived. Derivation: a_i<=N_i/N_{i-1} (recurrence N_i=a_i N_{i-1}+N_{i-2}); with (3) for j=i-1<=k: N_{j+1}/N_j <= D N_{k+1}/N_k (taking the reciprocal in (3)) and N_{k+1}/N_k<=M by (1). Consumes the hypothesis k in E with D satisfying (3) (statement hypothesis of dz:prop2.1, not an existence node). Index range 'i<=k+1' with j from 1. SOURCE_GAP: i=1 under the frozen reading j>=1 of (3): a_i<~DM for i<=k+1 follows only for i>=2 (j=i-1>=1; i=k+1 needs D>=1, which follows from j=k). For i=1, a_1<=D M is not derivable; one has a_1<=a_1 M with a_1=floor(1/alpha) depending on alpha, hence the alpha-dependence of the constant.

NODE: dz:prop2.1#cf-ratio
KIND: step
TITLE: N/p^-1 = N_k/N_{k-1} = [a_k,...,a_1] via rho_i=N_i/N_{i-1}=a_i+1/rho_{i-1}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#cf-ratio@L559-L565
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#cf-ratio@L559-L565
CONTRACT_ID: dz.prop21.cf-ratio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: rho_i=N_i/N_{i-1} satisfies rho_i=a_i+1/rho_{i-1}, rho_1=a_1; hence N/p^{-1} = N_k/N_{k-1} = [a_k,a_{k-1},...,a_1] as a regular continued fraction, with last convergent N_k/N_{k-1}; consequences consumed downstream (eq12, eq13, Cl-count, convergent-approx): numerator recurrence M_{l+1}=a_{k-l}M_l+M_{l-1}; gcd(c_l,M_l)=1; indexing convention: l is 1-based, the convergents of N/p^{-1} are M_l/c_l with M_1=a_k and M_k=N=N_k (the only reading consistent with DZ L566-L571)
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#pinv, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#pinv | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L559-L565 | identifies p^-1 with N_{k-1} so N/p^-1 is N_k/N_{k-1}
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L559-L565 | recurrences N_i=a_i N_{i-1}+N_{i-2}, N_0=1, N_1=a_1 and continued fraction convergent theory
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_reversed_data
LEAN_NOTE: reversed continuants (dz_reverse_ends)
NOTE: Recurrence display is cited from [7]; the identification with the reversed continued fraction is stated without argument. SOURCE NOTATION CLASH: later 'M_l/c_l' denote the convergents of N/p^-1 (numerators M_l, denominators c_l, so M_k=N) and are not the earlier M_k:=1/(N_k^2 abs(alpha-p_k/N_k)); the M in 'M^5', 'M^4' is the earlier M. Review slice-review-D: DZ l-index (L566-L571) is unpinned; stated 1-based here.

NODE: dz:prop2.1#eq12
KIND: step
TITLE: (12): M_{l+1} <~ M M_l for l<=k (convergent numerators of N/p^-1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq12@L566-L569
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq12@L566-L569
CONTRACT_ID: dz.prop21.eq12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: for 1<=l<=k-1 (1-based l as in dz:prop2.1#cf-ratio; M_0:=1 convention), M_l/c_l the convergents of N/p^{-1}
SOURCE_CONCLUSION: for 0<=l<=k-1: M_{l+1} <= C*D*M*M_l where M_l/c_l are the convergents of N/p^{-1}
CONSTANT_SCOPE: depends on D (and on alpha via a_1; see dz:prop2.1#ai-bound); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ai-bound, dz:prop2.1#cf-ratio, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ai-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L566-L569 | all partial quotients of N/p^-1 are a_1..a_k <~ DM
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L566-L569 | convergents of the reversed continued fraction satisfy M_{l+1}=a_{k-l}M_l+M_{l-1}
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L566-L569 | numerator recurrence M_{l+1}=a_{k-l}M_l+M_{l-1} for the reversed continued fraction
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_reversed_data
LEAN_NOTE: growth bound dzR_growth
NOTE: SOURCE_GAP (minor): 'for each l<=k' and index bookkeeping (which a_{k-l}); M_{l-1}<=M_l is used implicitly; constant depends on D.

NODE: dz:prop2.1#eq13
KIND: step
TITLE: (13): M_i >= M_{i-1}+M_{i-2} >= 2 M_{i-2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq13@L779-L787
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq13@L779-L787
CONTRACT_ID: dz.prop21.eq13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for the convergent numerators M_i of N/p^-1: M_i >= M_{i-1}+M_{i-2} >= 2 M_{i-2}, hence geometric growth M_{i+2m}>=2^m M_i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#cf-ratio, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | recurrence M_i=a M_{i-1}+M_{i-2} with partial quotient a>=1 (all a_i are positive integers)
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | numerator recurrence with partial quotients a>=1 and positive numerators
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dzR_two_step
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): inequality displayed with no derivation (a_i>=1, M_{i-1}>=M_{i-2}); initial indices not specified. Review slice-review-D: M_{i-1}>=M_{i-2} needs the initial convention M_0:=1 (or l>=2); state it.

NODE: dz:prop2.1#choose-l0
KIND: step
TITLE: Choice of l0: N delta/M^{3/2} <~ M_{l0}^{3/2} < N delta
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l0@L570-L574
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l0@L570-L574
CONTRACT_ID: dz.prop21.choose-l0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: printed (L570-L574), unconditional: choose l0 such that N delta/M^{3/2} <~ M_{l0}^{3/2} < N delta
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#eq12, dz:prop2.1#A-empty
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L570-L574 | (12) means consecutive M_l grow at most by factor <~ M, so the largest l with M_l^{3/2}<N delta satisfies M_{l0+1}^{3/2}>=N delta, giving the lower bound
EDGE: dz:prop2.1#A-empty | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | regime N delta<=100 / empty base case not covered by the printed choice
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: no separate l0 step (only one scale used)
NOTE: SOURCE_GAP (substantive): existence of l0 is asserted for all N,delta. It can fail: it needs some convergent numerator M_l with M_l^{3/2}<N delta, but M_1=a_k can be as large as ~DM and a_k^{3/2}>=N delta is possible even with N delta>100 (e.g. N=10^6, delta=10^-3, a_k=150). One must then allow the empty base case (M_0:=1, empty near range); the lower bound N delta/M^{3/2}<~1 then holds because a_k<=DM gives M^{3/2}>=(a_k/D)^{3/2}>~N delta. Also l0<=k-1 holds since M_k=N, N^{3/2}>=N delta. Regimes N delta<=100 handled by dz:prop2.1#A-empty.

NODE: dz:prop2.1#far-part
KIND: step
TITLE: Far part of the sum in (11) is <~_delta 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#far-part@L574-L606
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#far-part@L574-L606
CONTRACT_ID: dz.prop21.far-part
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M) * sum over n in [1,N] with abs(x-n/N)>=M_{l0}^{3/2}/N of abs((n*/N)/(Nx-n)) <= C_delta (the printed display L574-L576 bounds the sum of absolute values, (1/M) sum 1/i; valid for any sub-range of [0,1])
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#choose-l0, dz:prop2.1#reindex
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#choose-l0 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L574-L606 | cutoff M_{l0}^{3/2} with N delta/M^{3/2} <~ M_{l0}^{3/2} gives log(N/M_{l0}^{3/2}) <~ log M + log(1/delta)
EDGE: dz:prop2.1#reindex | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L574-L606 | the sum is the one produced by the rewriting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: no separate far part
NOTE: SOURCE_GAP: 'Reasoning as before' (grouping integer n by i=abs(Nx-n) with n*/N<=1) and the final step (log M+log(1/delta))/M <=_delta 1 not written out. Review slice-review-D: a bound on the absolute sum is what transfers to the sub-range delta>=abs(x-n/N)>=100/N used in (11); a bound on abs(sum) would not.

NODE: dz:prop2.1#near-rewrite
KIND: step
TITLE: Near part rewrites as (1/M) sum_{abs(j)<M_{l0}^{3/2}} {u+N_{k-1}j/N}/j + O(1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#near-rewrite@L607-L617
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#near-rewrite@L607-L617
CONTRACT_ID: dz.prop21.near-rewrite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M) sum_{n: abs(x-n/N)<M_{l0}^{3/2}/N} (n*/N)/(Nx-n) = (1/M) sum_{0<abs(j)<M_{l0}^{3/2}} {u+N_{k-1} j/N}/j + O(1) for some u in R
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#pinv, dz:prop2.1#choose-l0, dz:prop2.1#reindex
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#pinv | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L607-L617 | n*/N={N_{k-1} n/N} when p^-1=N_{k-1}
EDGE: dz:prop2.1#choose-l0 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L607-L617 | sets the truncation range M_{l0}^{3/2}
EDGE: dz:prop2.1#reindex | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L607-L617 | starts from the rewritten sum
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_main_sum
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): 'can be written as ... + O(1), where u is irrelevant' is asserted. Needs: j=n-n0 with n0 nearest integer to Nx so Nx-n=-(j-theta), abs(theta)<=1/2, u=N_{k-1} n0/N mod 1; replacement of 1/(j-theta) by 1/j costs sum 1/j^2 over j (O(1)) after dropping terms abs(j)<100 (the range excludes abs(x-n/N)<100/N) and the j=0 term, which the displayed formula leaves undefined; sign convention. u=N_{k-1} n_0/N mod 1 depends on x,N,k; every downstream estimate (Cl-count ... main-sum) must hold uniformly in u. The terms 0<abs(j)<100 added back cost (1/M) sum 1/abs(j)=O(1), absolute.

NODE: dz:prop2.1#small-j-bound
KIND: step
TITLE: (1/M) sum_{0<abs(j)<R} 1/abs(j) = O(1) for R<=M^5
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#small-j-bound@L618-L624
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#small-j-bound@L618-L624
CONTRACT_ID: dz.prop21.small-j-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M>=1
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M) sum_{0<abs(j)<=M^{15/2}} 1/abs(j) <= C (absolute; trivially 2(1+7.5 log M)/M); covers both uses: the trivial case abs(j)<M_{l0}^{3/2}<N<M^5 and abs(j)<=M_{l1}^{3/2}
CONSTANT_SCOPE: C absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_small_j_harmonic
LEAN_NOTE: not used by the final assembly
NOTE: Trivial harmonic bound. Review slice-review-D: the earlier claim "also |j|<=M_{l1}^{3/2} since M_{l1}<M^5" was wrong (M_{l1}<M^5 gives M_{l1}^{3/2}<M^{15/2}, not M^5); range corrected to M^{15/2}. SOURCE_GAP (minor): j=0 term excluded silently.

NODE: dz:prop2.1#choose-l1
KIND: step
TITLE: Case split and choice of l1<l0 with M^4 <~ M_{l1} < M^5
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l1@L618-L624
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l1@L618-L624
CONTRACT_ID: dz.prop21.choose-l1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: printed dichotomy (L618-L622): either M^5>N (trivial case) or otherwise there is l1<l0 with M^4 <~ M_{l1} < M^5
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#eq12, dz:prop2.1#choose-l0, dz:prop2.1#small-j-bound
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | jumps of M_l by factor <~ M let one land M_l in [c M^4, M^5)
EDGE: dz:prop2.1#choose-l0 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | l1<l0 and M_{l0} lower bound control which case applies
EDGE: dz:prop2.1#small-j-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | trivial case and restriction abs(j)<=M_{l1}^{3/2}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: single scale l1, no dichotomy
NOTE: SOURCE_GAP (substantive): the printed dichotomy on N is wrong: for N>=M^5 one only has M_{l0}>~(delta N)^{2/3}/M, and at N~M^5 M_{l0}<~M^{10/3}<M^4, so no l1<l0 with M_{l1}>=cM^4 exists, while the printed "otherwise" asserts it. The correct dichotomy is on M_{l0}: M_{l0}<M^5 (then abs(j)<M_{l0}^{3/2}<M^{15/2}, trivial by dz:prop2.1#small-j-bound) versus M_{l0}>=M^5 (then l1:=largest l with M_l<M^5 satisfies M_{l1}>~M^4 by (12), provided the first numerator a_k<M^5; if a_k>=M^5 then M^4<=D, a bounded case). Also the closed ranges M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2} overlap at endpoints. The extractor graph models the repaired dichotomy.

NODE: dz:prop2.1#convergent-approx
KIND: step
TITLE: Convergent approximation abs(N_{k-1}/N - c_l/M_l)<=1/(M_l M_{l+1})
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#convergent-approx@L625-L631
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#convergent-approx@L625-L631
CONTRACT_ID: dz.prop21.convergent-approx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for l1<=l<=l0-1: abs(N_{k-1}/N - c_l/M_l) <= 1/(M_l M_{l+1})
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#cf-ratio, ext:niven1966
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L625-L631 | p^-1/N=N_{k-1}/N has convergents c_l/M_l (index shift) from the reversed continued fraction
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L625-L631 | best-approximation bound abs(x-c/M)<=1/(M_l M_{l+1}) for a convergent
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dzR_approx
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): the index shift 'lth convergent of p^-1/N is c_{l-1}/M_{l-1}' is asserted ('It is known'), and the last convergent equals p^-1/N.

NODE: dz:prop2.1#Cl-def
KIND: definition
TITLE: Definition of C_l (with its constant K)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-def@L662-L670
PROOF_SOURCE: -
CONTRACT_ID: dz.prop21.Cl-def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u real; l1<=l<=l0-1
SOURCE_QUANTIFIERS: u, l
SOURCE_CONCLUSION: C_l := {j : M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2}, dist(u+c_l j/M_l,Z) >~ M^{1/2} M_l^{-1/2}} (the implicit constant K is unspecified in print)
CONSTANT_SCOPE: K absolute, fixed after the constant of dz:prop2.1#shift-bound (K >= 2x that constant) and before dz:prop2.1#Cl-count / frac-stability; one K shared by Cl-count and frac-stability
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#cf-ratio, dz:prop2.1#shift-bound
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-def@L662-L670 | C_l is defined from the convergent data (M_l,c_l)
EDGE: dz:prop2.1#shift-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-def@L662-L670 | K is fixed above 2x the shift-bound constant
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-review-D
REVIEWER: global-review-1
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_block_error_count
LEAN_NOTE: exceptional set defined in the count
NOTE: SOURCE_GAP (minor): print says ">~" without constant; Cl-count counts the complement with "<~" and frac-stability needs ">=K eps" with K above the shift-bound constant, so the constant is a shared witness. Proposed by slice-review-D. global-review-1: dependencies corrected and node accepted.

NODE: dz:prop2.1#shift-bound
KIND: step
TITLE: abs(N_{k-1}j/N - c_l j/M_l) <~ M^{1/2} M_l^{-1/2} for M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#shift-bound@L632-L661
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#shift-bound@L632-L661
CONTRACT_ID: dz.prop21.shift-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2}: abs(N_{k-1}j/N - c_l j/M_l) <= M_{l+1}^{3/2}/(M_l M_{l+1}) <= C*M^{1/2} M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#convergent-approx, dz:prop2.1#eq12
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#convergent-approx | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L632-L644 | multiply by abs(j)
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L632-L661 | M_{l+1}<~M M_l turns M_{l+1}^{1/2}/M_l into M^{1/2}M_l^{-1/2}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_block_bound
LEAN_NOTE: -
NOTE: -

NODE: dz:prop2.1#Cl-count
KIND: step
TITLE: Counting: number of j in the block outside C_l is <~ M_{l+1}^{3/2} M^{1/2} M_l^{-1/2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-count@L662-L708
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-count@L662-L708
CONTRACT_ID: dz.prop21.Cl-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: for every real u; l1<=l<=l0-1
SOURCE_CONCLUSION: with C_l={M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2}: dist(u+c_l j/M_l,Z) >~ M^{1/2}M_l^{-1/2}}: card of block minus C_l <= C*M_{l+1}^{3/2} M^{1/2} M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#cf-ratio, dz:prop2.1#eq12, ext:niven1966, dz:prop2.1#Cl-def
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | gcd(c_l,M_l)=1 for convergents so j->c_l j mod M_l is a bijection on residues
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | M_{l+1}<~M M_l relates block length to M_l
EDGE: ext:niven1966 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | gcd(c_l,M_l)=1 for every convergent; cf-ratio does not state it separately
EDGE: dz:prop2.1#Cl-def | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L662-L708 | C_l is defined there and its complement is counted here
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_block_exception_count
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): 'It follows that' with no argument. Needs coprimality of c_l, M_l, counting j in a window of length L with dist(u+c_l j/M_l,Z)<=eps is <=(L/M_l+1)(2 eps M_l+1), and verifying this is <~ L eps using L>=M_l^{3/2}, eps=M^{1/2}M_l^{-1/2}, M_l>=M. The definition of C_l uses '>~' with an unspecified constant (must be at least twice the constant in shift-bound). Review slice-review-D: M_l>=M^4>=M is NOT needed (the count (L/M_l+1)(2 eps M_l+1)<~L eps needs only M_{l+1}^{3/2}>=M_l and eps M_l=M^{1/2}M_l^{1/2}>=1, both automatic); edge to choose-l1 removed.

NODE: dz:prop2.1#frac-stability
KIND: step
TITLE: For j in C_l: abs({u+N_{k-1}j/N}-{u+c_l j/M_l}) <~ M^{1/2}M_l^{-1/2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#frac-stability@L682-L708
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#frac-stability@L682-L708
CONTRACT_ID: dz.prop21.frac-stability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: for every real u; j in C_l
SOURCE_CONCLUSION: for j in C_l: abs({u+N_{k-1}j/N}-{u+c_l j/M_l}) <= C*M^{1/2}M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#shift-bound, dz:prop2.1#Cl-def
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#shift-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | perturbation of the argument by <~ M^{1/2}M_l^{-1/2} while the distance of u+c_l j/M_l to Z is >~ the same scale, so the fractional parts do not jump
EDGE: dz:prop2.1#Cl-def | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L662-L708 | the constant K in C_l must be at least twice the shift-bound constant (shared-constant coordination)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_fract_stability_bound
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): requires the constant in the definition of C_l to be at least twice the shift-bound constant; unspecified in print.

NODE: dz:prop2.1#error-block
KIND: step
TITLE: Block error estimate <~ M^2 M_l^{-1/2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#error-block@L709-L778
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#error-block@L709-L778
CONTRACT_ID: dz.prop21.error-block
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: for every real u; l1<=l<=l0-1
SOURCE_CONCLUSION: abs(sum_{M_l^{3/2}<abs(j)<M_{l+1}^{3/2}} {u+N_{k-1}j/N}/j - sum {u+c_l j/M_l}/j) <= C*M^2 M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#Cl-count, dz:prop2.1#frac-stability, dz:prop2.1#eq12, dz:prop2.1#Cl-def
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#Cl-count | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | terms with j outside C_l: count times 1/M_l^{3/2}
EDGE: dz:prop2.1#frac-stability | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | terms with j in C_l: sum of difference times 1/abs(j)
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | M_{l+1}^{3/2}/M_l^{3/2}<=(C M)^{3/2} gives M^{3/2}M^{1/2}=M^2 and log(M_{l+1}/M_l)<~log M<=M^{1/2}
EDGE: dz:prop2.1#Cl-def | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | j in C_l versus its complement split the block sum
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_scaled_block_error
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): the harmonic sums over C_l (M^{1/2}M_l^{-1/2} log M) and over the complement (count/M_l^{3/2}) are summarized in one display. Uses elementary sum over a block of 1/abs(j) <~ log(M_{l+1}/M_l) <~ log M <= M^{1/2}; closed versus strict range noted.

NODE: dz:prop2.1#error-sum
KIND: step
TITLE: Sum of block errors for l1<=l<=l0-1 is <~ 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#error-sum@L779-L787
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#error-sum@L779-L787
CONTRACT_ID: dz.prop21.error-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum_{l=l1}^{l0-1} M^2 M_l^{-1/2} <= C
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#error-block, dz:prop2.1#eq13, dz:prop2.1#choose-l1
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#error-block | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | each block error is <~ M^2 M_l^{-1/2}
EDGE: dz:prop2.1#eq13 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | geometric growth M_l>=2^{(l-l1)/2}M_{l1}
EDGE: dz:prop2.1#choose-l1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | M_{l1}>=c M^4 so first term is M^2/M^2<=C
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: uses dz_inv_sqrt_sum
NOTE: -

NODE: dz:prop2.1#residue-harmonic
KIND: step
TITLE: sup_P abs(sum_{M_l^{3/2}<abs(j)<=P, j=r mod M_l} 1/j) = O(M_l^{-3/2})
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#residue-harmonic@L788-L835
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#residue-harmonic@L788-L835
CONTRACT_ID: dz.prop21.residue-harmonic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_l>=1 integer
SOURCE_QUANTIFIERS: r mod M_l
SOURCE_CONCLUSION: for every residue r mod M_l: sup_{P>M_l^{3/2}} abs(sum_{M_l^{3/2}<abs(j)<=P, j=r mod M_l} 1/j) <= C*M_l^{-3/2}
CONSTANT_SCOPE: C absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_residue_harmonic
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): 'since actually ... = O(1/M_l^{3/2})' is stated with no proof. As printed the sum runs over both signs of j; the cancellation comes from pairing j>0 in class r with abs(j) in class -r (terms 1/(aM_l+r)-1/((a+1)M_l-r) are O(1/(a^2 M_l)), summed over a>=M_l^{1/2}), plus one boundary term at P and at the lower cutoff. One-sided sums are only O((1/M_l)log), so the pairing must be explicit.

NODE: dz:prop2.1#main-block
KIND: step
TITLE: Main term of a block: sum {u+c_l j/M_l}/j = sum_r {u+c_l r/M_l} * (class sum) is O(M_l^{-1/2})
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#main-block@L788-L835
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#main-block@L788-L835
CONTRACT_ID: dz.prop21.main-block
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: for every real u (u arbitrary; the class weights {u+c_l r/M_l}<=1); l1<=l<=l0-1
SOURCE_CONCLUSION: abs(sum_{M_l^{3/2}<abs(j)<M_{l+1}^{3/2}} {u+c_l j/M_l}/j) <= C*M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#residue-harmonic
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#residue-harmonic | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L811-L835 | group j by residue class r mod M_l; fractional part depends only on r; multiply each class sum O(M_l^{-3/2}) by weight <=1 and sum over M_l classes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_weighted_annulus
LEAN_NOTE: -
NOTE: The regrouping {u+c_l j/M_l}={u+c_l r/M_l} for j=r mod M_l (c_l integer) is routine.

NODE: dz:prop2.1#main-sum
KIND: step
TITLE: Sum over l1<=l<=l0-1 of main terms is <~ 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#main-sum@L836-L856
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#main-sum@L836-L856
CONTRACT_ID: dz.prop21.main-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: sum_{l=l1}^{l0-1} abs(sum_{M_l^{3/2}<abs(j)<M_{l+1}^{3/2}} {u+c_l j/M_l}/j) <= C
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#main-block, dz:prop2.1#eq13, dz:prop2.1#choose-l1
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#main-block | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L836-L856 | each block is O(M_l^{-1/2})
EDGE: dz:prop2.1#eq13 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L836-L856 | geometric growth of M_l makes sum_l M_l^{-1/2} bounded
EDGE: dz:prop2.1#choose-l1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L836-L856 | summation starts at l1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: -
NOTE: DZ's last display uses dummy variable k for j; ignore.

NODE: dz:prop2.1#eq11
KIND: claim
TITLE: (11): (1/M) abs(sum_{n in [1,N], delta>=abs(x-n/N)>=100/N} (n*/N)/(Nx-n)) = O(1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq11@L550-L856
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq11@L550-L856
CONTRACT_ID: dz.prop21.eq11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M)*abs(sum_{n in [1,N], delta>=abs(x-n/N)>=100/N} (n*/N)/(Nx-n)) <= C (C depends on delta and D)
CONSTANT_SCOPE: C depends on delta, on D and on alpha (via a_1); uniform in u
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#far-part, dz:prop2.1#near-rewrite, dz:prop2.1#choose-l1, dz:prop2.1#small-j-bound, dz:prop2.1#error-sum, dz:prop2.1#main-sum, dz:prop2.1#A-empty
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#far-part | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L574-L606 | contributes the part abs(x-n/N)>=M_{l0}^{3/2}/N
EDGE: dz:prop2.1#near-rewrite | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L607-L617 | rewrites the rest as a sum over j
EDGE: dz:prop2.1#choose-l1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | splits the j-range at M_{l1}^{3/2} (or trivial case)
EDGE: dz:prop2.1#small-j-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | abs(j)<=M_{l1}^{3/2} part is O(1)
EDGE: dz:prop2.1#error-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | replacement of N_{k-1}/N by c_l/M_l costs O(1) in total
EDGE: dz:prop2.1#main-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L836-L856 | the c_l/M_l sums are O(1) in total
EDGE: dz:prop2.1#A-empty | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | regimes N delta<=100 and empty near range where (11) is vacuous or reduces to the far part
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_multiscale
LEAN_NOTE: -
NOTE: Labeled target display; closes with 'By putting everything together we conclude that (11) holds'. Constant depends on delta (far part) and on D (via (12)). Note: in the l0 undefined regime (A empty) (11) is vacuous. SOURCE_GAP: the final assembly "By putting everything together we conclude that (11) holds" (L856) hides a block decomposition and case split not written in print: (11) range = far part | near part; near part = j-sum + O(1); j-sum split into abs(j)<=M_{l1}^{3/2} (small-j) and blocks l1..l0-1, each block = (N_{k-1}/N-term) = (c_l/M_l-term) + error; the trivial case bypasses l1. The closed range <=delta in (11) versus the strict <delta in A is recorded.

NODE: dz:prop2.1#exp-sum-bounded
KIND: step
TITLE: abs(exp(sum_{n in A} z_n)) ~ 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#exp-sum-bounded@L484-L856
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#exp-sum-bounded@L484-L856
CONTRACT_ID: dz.prop21.exp-sum-bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: exist c<=C depending on delta, D: c <= abs(exp(sum_{n in A} z_n)) <= C
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#taylor, dz:prop2.1#reindex, dz:prop2.1#eq11, dz:prop2.1#t-and-eq10, dz:prop2.1#A-empty
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#taylor | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | sum z_n = -t*Sigma' + O(1) with Sigma' the n*-sum (after reindexing)
EDGE: dz:prop2.1#reindex | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | identifies Sigma' with the sum in (11)
EDGE: dz:prop2.1#eq11 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L550-L550 | abs(t*Sigma')=M abs(t)*(1/M)abs(Sigma')<=C by M abs(t)=1
EDGE: dz:prop2.1#t-and-eq10 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L469-L483 | M abs(t)=1, t real so exponent is real and abs(exp(w))=exp(Re w)
EDGE: dz:prop2.1#A-empty | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L550-L550 | sum over A vanishes when A is empty
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRTSym.dz_A_sum
LEAN_NOTE: sum over middle offsets replaces the set A
NOTE: SOURCE_GAP: the conclusion 'abs(exp(sum z_n)) ~ 1' is never written; DZ stop at (11). One line: abs(exp(w))=exp(Re w), Re w=-t*Sigma'+O(1)=O(1).

NODE: dz:prop2.1#assembly
KIND: step
TITLE: Assembly of (5): prod_{n<=N} abs(e(x)-e(alpha n)) ~_delta 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#assembly@L197-L856
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#assembly@L197-L856
CONTRACT_ID: dz.prop21.assembly
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: exist c1,c2>0 (dep. on delta, alpha, D) with c2 <= prod_{n=1}^N abs(e(x)-e(alpha n)) <= c1
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#root-product-size, dz:prop2.1#est7, dz:prop2.1#est8, dz:prop2.1#A-product-exp, dz:prop2.1#exp-sum-bounded, dz:prop2.1#window, dz:prop2.1#ratio-identity, dz:prop2.1#small-N, dz:prop2.1#A-empty
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#root-product-size | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L197-L230 | benchmark prod abs(e(x)-e(np/N)) = abs(e(Nx)-1) ~_delta 1
EDGE: dz:prop2.1#est7 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | ratio over the n_i group
EDGE: dz:prop2.1#est8 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | ratio over the group n not n_i, dist>=delta
EDGE: dz:prop2.1#A-product-exp | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | ratio over the group A reduces to abs(exp(sum z_n))
EDGE: dz:prop2.1#exp-sum-bounded | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L856 | abs(exp(sum z_n)) ~ 1
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L245-L258 | partition [1,N]={n_i} + {n not n_i, dist>=delta} + A
EDGE: dz:prop2.1#ratio-identity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L300-L356 | ratio over n not n_i equals abs(1+z_n); est8 and A-product-exp state the products
EDGE: dz:prop2.1#small-N | source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258 | regime 100<N<200 is discharged by the separate argument
EDGE: dz:prop2.1#A-empty | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | regime N delta<=100 discharged separately
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.dz_assembly
LEAN_NOTE: -
NOTE: SOURCE_GAP: DZ never state the final multiplication of the four ratios (n_i group, dist>=delta group, A group, benchmark product) nor that N-independence of the constants follows because each bound is uniform in N and x; also the case N<=200 / A empty (see window, choose-l0). Remark 2.2 (constant independent of N) is recorded in CONSTANT_SCOPE of the root. The partition [1,N]={n_i} + {n!=n_i, dist>=delta} + A has an equality overlap at dist=delta between (8) <= and A strict <; harmless.

NODE: dz:prop2.1
KIND: proposition
TITLE: DZ Proposition 2.1: uniform two-sided bound on prod abs(e(x)-e(alpha n))
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#prop2.1@L167-L195
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#proof-prop2.1@L197-L856
CONTRACT_ID: dz.prop21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (0,1) irrational; E subset N and D with (3) for each k in E (j from 1 to k); 0<delta<1/100; k in E odd with N_k>100; x in [0,1] with min{dist(x,Z)/N, dist(x-n alpha,Z), dist(x-n/N,Z): 1<=n<=N}>=delta/N
SOURCE_QUANTIFIERS: alpha, E, D, delta; exists c1,c2>0; for all k in E odd with N_k>100; for all x in [0,1] satisfying (4)
SOURCE_CONCLUSION: c2 <= prod_{n=1}^{N_k} abs(e(x)-e(alpha n)) <= c1 (the relation ~_delta 1)
CONSTANT_SCOPE: c1,c2 depend only on alpha, E, D, delta; not on k, N, x
FROZEN_FILE: HRTSym/Frozen/DZProp21.lean
FROZEN_DECL: HRTSym.dz_prop21
FROZEN_ANCHOR_ID: DZProp21_v1
FROZEN_ABI_SHA256: 18072f5fe33b6d09488e38776bf9aa8dd33dd8662ac3fb673b61673cfb9e56a6
DEPS: dz:prop2.1#assembly
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#assembly | source/demeter-zaharescu-2012-jmaa.extracted.txt#proof-prop2.1@L197-L856 | the proof ends by comparing the product to abs(e(Nx)-1) via the three ratio groups
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D
LEAN_STATUS: PROVED
LEAN_REF: HRTSym.dz_prop21
LEAN_NOTE: sealed frozen anchor
NOTE: FROZEN anchor DZProp21_v1. Printed (3) takes j<=k without lower limit; frozen reading j from 1 (decision D-2..D-4). Remark 2.2: constants c1,c2 independent of N (and k, x). Implicit constants in DZ ('no parameter specified') depend on 'fundamental parameters of Thm 1.4' i.e. alpha, E, D; frozen statement makes this explicit. Hypothesis (3) (k in E) is consumed inside ai-bound, not through the existence node dz:eq3. CONSTANT_SCOPE reading "alpha,E,D,delta" is an author-approved interpretation (D-2..D-4) of DZ "depend on the (harmless) fundamental parameters introduced in the proof of Thm 1.4" (txt L128; the printed list at L918 is D, alpha, beta, A, B, F, eps_i, c1, c2, d, m, gamma). Hypothesis E not required infinite, D not D(alpha): more general than print.

NODE: ext:demeter2012
KIND: external
TITLE: Theorem 1.4 (demeter2012proof)
STATEMENT_SOURCE: external:demeter2012proof#Theorem-1.4
PROOF_SOURCE: -
CONTRACT_ID: ext:demeter2012
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R); Lambda a (2,2) configuration: four distinct points of R x R such that two distinct parallel lines each contain exactly two of them (DZ Definition 1.2)
SOURCE_QUANTIFIERS: forall nonzero g in L2(R); forall (2,2) configurations Lambda
SOURCE_CONCLUSION: Theorem 1.4 (DZ, J. Math. Anal. Appl. 388 (2012) p.152): Conjecture 1.1 holds for all (2,2) configurations, i.e. G(g,Lambda) is linearly independent; moreover for the special (2,2) configuration (0,0),(1,0),(0,alpha),(1,beta) no nontrivial solution f satisfies the minimal decay lim_{|n|->infinity, n in Z} |f(x+n)|=0 for a.e. x
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1/R-4
NOTE: Statement as printed in DZ Theorem 1.4 (txt L113; PDF p.152). Cited by P at L218 (with demeter2010linear), L1667-L1668. It is a full theorem, strictly larger than the frozen dz:prop2.1, which is only one ingredient of its proof; per EXTERNAL_POLICY it must be proved or bypassed before dependents are credited.

NODE: ext:heil1996
KIND: external
TITLE: collinear and three-point cases (heil1996linear)
STATEMENT_SOURCE: external:heil1996linear#collinear-and-three-point-cases
PROOF_SOURCE: -
CONTRACT_ID: ext:heil1996
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R); Lambda a finite set of distinct points of R x R that is collinear, or Lambda has at most three points
SOURCE_QUANTIFIERS: forall nonzero g; forall such finite Lambda
SOURCE_CONCLUSION: G(g,Lambda) is linearly independent: (a) finite collinear configurations (P L215-L216, L190 "collinear configurations", also DZ txt L62 "follows trivially when collinear"); (b) systems with at most three distinct shifts (P L190-L191; P L1598 cites heil1996linear together with linnell1999neumann for three distinct points)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-4/R-5/R-6
NOTE: SOURCE_GAP: P pins the statement only through its citations (L190-L191, L215-L216, L1598, L1666-L1667); noncollinear triples are also covered by ext:linnell1999 (they lie in a full-rank lattice). Exact HRT96 statement not printed in the corpus.

NODE: ext:linnell1999
KIND: external
TITLE: main theorem (linnell1999neumann)
STATEMENT_SOURCE: external:linnell1999neumann#main-theorem
PROOF_SOURCE: -
CONTRACT_ID: ext:linnell1999
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R); Lambda a finite subset of a full-rank lattice A Z^2 (A in GL_2(R)) in R x R
SOURCE_QUANTIFIERS: forall nonzero g in L2(R); forall finite Lambda subset A Z^2
SOURCE_CONCLUSION: G(g,Lambda) is linearly independent (Linnell 1999: finite subsets of translates of lattices; P L215, L882-L885, L1388-L1390, L1418-L1420; DZ txt L62)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2/R-4/R-5
NOTE: Statement as consumed in P at L882-L885, L1388-L1390, L1418-L1420; in particular covers any three noncollinear points. Exact Linnell theorem statement is not printed in the corpus beyond P and DZ L62.

NODE: ext:okoudjou2019.thm6
KIND: external
TITLE: Theorem 6 (okoudjou2019extension)
STATEMENT_SOURCE: external:okoudjou2019extension#Theorem-6
PROOF_SOURCE: -
CONTRACT_ID: ext:okoudjou2019.thm6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R); symmetric (3,2) configuration Lambda_0={(0,0),(0,1),(0,-1),(a,b),(a,-b)} (the n=1 case of Lambda_n); unspecified arithmetic hypotheses on (a,b) and, in one case, real-valued g
SOURCE_QUANTIFIERS: forall g satisfying the (unprinted) hypotheses; the quantification over (a,b) is not printed
SOURCE_CONCLUSION: G(g,Lambda_0) is linearly independent in the cases settled by [OP19, Theorem 6] ("completes the symmetric (3,2) case previously treated under arithmetic and, in one case, real-valuedness hypotheses", P L267-L269; "the cases settled in [OP19]", P L859)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: DISPUTED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1
NOTE: SOURCE_GAP: P does not print the hypotheses of OP19 Theorem 6; the a-rational regime is attributed to it only by complement (L267-L269, L855-L858); see project route R-1. DISPUTED (slice-review-B): the statement cannot be pinned from the corpus; consumed only through thm:32#case-a-rational, which needs an author route ruling.

NODE: ext:okoudjou2019.cor2
KIND: external
TITLE: Corollary 2 (okoudjou2019extension)
STATEMENT_SOURCE: external:okoudjou2019extension#Corollary-2
PROOF_SOURCE: -
CONTRACT_ID: ext:okoudjou2019.cor2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 != g in L2(R) (normalized ||g||_2=1 for the extension function, P L1615-L1616); Lambda_3 three distinct points of R x R
SOURCE_QUANTIFIERS: forall nonzero g; forall three distinct points Lambda_3
SOURCE_CONCLUSION: the extension-failure set E(g,Lambda_3)={lambda: pi(lambda)g in span G(g,Lambda_3)} (the level set where the OP19 extension function equals 1) is bounded (P L1637-L1639: "Boundedness follows from [OP19, Corollary 2]")
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-3
NOTE: SOURCE_GAP (minor): the exact OP19 Corollary 2 statement and its hypotheses (e.g. normalization of g) are not printed; the statement above is the form consumed by prop:Ebasic.i.

NODE: ext:groc2001.metaplectic
KIND: external
TITLE: Section 9.4 (Groc2001)
STATEMENT_SOURCE: external:Groc2001#Section-9.4
PROOF_SOURCE: -
CONTRACT_ID: ext:groc2001.metaplectic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A in SL_2(R) (linear symplectic part of an affine change of coordinates of R x R); finite Lambda subset R x R; g in L2(R)
SOURCE_QUANTIFIERS: forall A in SL_2(R) and forall g
SOURCE_CONCLUSION: there is a metaplectic unitary U_A on L2(R) with pi(Az)=c(z) U_A pi(z) U_A^{-1} for a unimodular scalar c(z); hence G(g,Lambda) is linearly independent iff G(U_A g,A Lambda) is (P L1150-L1161 citing [Groc2001, Section 9.4])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no metaplectic shear (w11_core)
NOTE: Statement as consumed at P L1153-L1161 and L1580-L1581; translation invariance of independence is separate (sec1#counterexample-configs#translation / prop:Ebasic.iii#cocycle).

NODE: ext:mean-ergodic
KIND: external
TITLE: von Neumann mean ergodic theorem (-)
STATEMENT_SOURCE: external:standard#von-Neumann-mean-ergodic-theorem
PROOF_SOURCE: -
CONTRACT_ID: ext:mean-ergodic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R an irrational rotation of the circle R/Z; f,h in L2(R/Z)
SOURCE_QUANTIFIERS: forall such R,f,h
SOURCE_CONCLUSION: (1/H) sum_{n<H} <f o R^n, h> -> (int f)(int h) as H->infinity (mean ergodic theorem with ergodicity of the irrational rotation); in P: Cesaro averages of |S cap F_n^{-1}(S)| tend to |S|^2 (L997-L1004)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: slice-review-B
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-7
NOTE: Not in the bibliography (standard von Neumann mean ergodic theorem). SOURCE_GAP (minor): ergodicity of the irrational rotation is a hidden premise; see subsec3.3#choose-n.
NODE: thm:32#route-sec3
KIND: route
TITLE: Route 1 for Theorem 3.1: Section 3 case analysis
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thm:32@L847-L849
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-proof@L851-L1133
CONTRACT_ID: paper.thm31.route-sec3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R), g != 0; Lambda_0={(0,0),(0,1),(0,-1),(a,b),(a,-b)} with real a,b, ab != 0
SOURCE_QUANTIFIERS: forall nonzero g in L^2(R); forall real a,b with ab != 0
SOURCE_CONCLUSION: G(g,Lambda_0) is linearly independent (five distinct points)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#normalization, thm:32#case-split, subsec3.1, subsec3.2, subsec3.3, thm:32#case-a-rational
ROUTES: -
ROUTE_FOR: thm:32
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L851-L860 | theorem is proved for the normalized (a,b>0, dilated) configuration; regimes are stated in normalized a,b,v=ab
EDGE: thm:32#case-split | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860 | the three regimes plus the residual cases exhaust all a,b>0
EDGE: subsec3.1 | source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L886 | regime (1): b rational
EDGE: subsec3.2 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L889-L975 | regime (2): a,b irrational, v rational
EDGE: subsec3.3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L979-L1133 | regime (3): a,b,v irrational
EDGE: thm:32#case-a-rational | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860 | residual regime a rational (any b) is the part attributed to the cited paper; modeled as its own step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-1
NOTE: Proposed by global-review-1 (G-2), adopted by orchestrator ruling. DEPS are exactly the former DEPS of thm:32. Needs ext:okoudjou2019.thm6 (DISPUTED, via thm:32#case-a-rational) and ext:demeter2012 (via sec2#relation-coeffs-nonzero). SG approved routes R-1..R-7 on 2026-12-21 (docs/approvals/2026-12-21-routes.md).

NODE: thm:32#route-thmA
KIND: route
TITLE: Route 2 for Theorem 3.1: specialization of Theorem A at n=1
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thm:32@L847-L849
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-thmA-remark@L265-L268
CONTRACT_ID: paper.thm31.route-thmA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R), g != 0; Lambda_0={(0,0),(0,1),(0,-1),(a,b),(a,-b)} with real a,b, ab != 0
SOURCE_QUANTIFIERS: forall nonzero g in L^2(R); forall real a,b with ab != 0
SOURCE_CONCLUSION: G(g,Lambda_0) is linearly independent (five distinct points)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:two-lines
ROUTES: -
ROUTE_FOR: thm:32
EDGE: review:two-lines | source/arxiv-2607.26878v2-Revision.tex#intro-thmA-remark@L265-L268 | "When n=1, the theorem completes the symmetric (3,2) case"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.thm31_of_thmA
LEAN_NOTE: -
NOTE: Proposed by global-review-1 (G-2), adopted by orchestrator ruling. Instance F={-1,0,1}, b1=b, b2=-b; Lambda_0 has five distinct points since ab != 0. No cycle: review:two-lines does not depend on thm:32. SG approved routes R-1..R-7 on 2026-12-21 (docs/approvals/2026-12-21-routes.md). This node encodes route R-1.

NODE: review:two-lines#r2
KIND: route
TITLE: R-2: Linnell-free proof of Theorem A
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:two-lines@L235-L243
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-2
CONTRACT_ID: route.R-2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F subset Z finite nonempty; a != 0; b1,b2 real distinct; 0!=g in L^2(R); Lambda={(0,k):k in F} cup {(a,b1),(a,b2)}
SOURCE_QUANTIFIERS: forall F, a, b1, b2, g
SOURCE_CONCLUSION: G(g,Lambda) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#normalization, eq:ch6_relation, lem:vanish#nonzero-PQ, sec4#good-set, sec4#case2, sec4#case3, sec4#case4, subsec3.2#periodicity, subsec3.2#block-cancel, rem:sequence
ROUTES: -
ROUTE_FOR: review:two-lines
EDGE: sec4#normalization | external:HRTSym-DEVIATIONS#R-2 | normalized configuration
EDGE: eq:ch6_relation | external:HRTSym-DEVIATIONS#R-2 | scalar recurrence
EDGE: lem:vanish#nonzero-PQ | external:HRTSym-DEVIATIONS#R-2 | P_n and Q not identically zero
EDGE: sec4#good-set | external:HRTSym-DEVIATIONS#R-2 | good set with decay
EDGE: sec4#case2 | external:HRTSym-DEVIATIONS#R-2 | a irrational, v rational: case (2) argument
EDGE: sec4#case3 | external:HRTSym-DEVIATIONS#R-2 | a, v irrational: case (3) argument (choice of n, point selection, conjugate identity, orbit and boundary estimates)
EDGE: sec4#case4 | external:HRTSym-DEVIATIONS#R-2 | a rational, v irrational: case (4) argument
EDGE: subsec3.2#periodicity | external:HRTSym-DEVIATIONS#R-2 | a and v rational (and constant modulus of Q): moduli of P_n and Q periodic
EDGE: subsec3.2#block-cancel | external:HRTSym-DEVIATIONS#R-2 | periodic block cancellation gives a fixed positive lower bound
EDGE: rem:sequence | external:HRTSym-DEVIATIONS#R-2 | it suffices to contradict the decay along a subsequence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.relNoSol_of_parts
LEAN_NOTE: case split in Infra/ThmAIrr*, ThmARat
NOTE: Approved project route R-2 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof. Folded into this node (graph-review-6): the reduction from general (F,a,b1,b2) to the normalized relation with a unimodular phase e(-beta alpha t), proved directly (HRTSym.thmA_of_relNoSol, w11_ae_of_not_li, w11_core) without the shear or ext:groc2001.metaplectic. Case premises are discharged here by the case split: d1 d2 != 0 in the main cases; if one of d1,d2 vanishes then abs(Q) is constant (periodic argument), and if d1=d2=0 or all c_k=0 then g=0. Case (3) is applied without b irrational, which R-2 states is unused.

NODE: prop:Ebasic.i#bounded#r3
KIND: route
TITLE: R-3: Boundedness from vanishing of the STFT at infinity
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-3
CONTRACT_ID: route.R-3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is bounded
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E, sec1#tfshift, sec5#tfshift-continuous
ROUTES: -
ROUTE_FOR: prop:Ebasic.i#bounded
EDGE: def:E | external:HRTSym-DEVIATIONS#R-3 | span V of three shifts
EDGE: sec1#tfshift | external:HRTSym-DEVIATIONS#R-3 | shifts are isometries, so every shift keeps the norm of g
EDGE: sec5#tfshift-continuous | external:HRTSym-DEVIATIONS#R-3 | continuity of shifts used by the STFT decay argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s3_tendsto_stft_cocompact
LEAN_NOTE: used in Provider.thmC_isCompact
NOTE: Approved project route R-3 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: prop:Econstraints.C1#r4
KIND: route
TITLE: R-4: (C1) by unitary reduction to modulations or translations
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1659-L1659
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-4
CONTRACT_ID: route.R-4.C1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3, line ell
SOURCE_CONCLUSION: card(E cap ell)<=3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:Ebasic.ii, sec1#tfshift
ROUTES: -
ROUTE_FOR: prop:Econstraints.C1
EDGE: prop:Ebasic.ii | external:HRTSym-DEVIATIONS#R-4 | four points of E give a dependent system
EDGE: sec1#tfshift | external:HRTSym-DEVIATIONS#R-4 | covariance of shifts under chirp, dilation and Fourier
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s5_lineCondC1
LEAN_NOTE: -
NOTE: Approved project route R-4 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: prop:Econstraints.C2#r4
KIND: route
TITLE: R-4: (C2) from Theorem A after normalizing the lines
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1660-L1661
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-4
CONTRACT_ID: route.R-4.C2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3, direction
SOURCE_CONCLUSION: for each direction at most one line in that direction contains >=2 points of E
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:two-lines, prop:Ebasic.ii, sec1#tfshift
ROUTES: -
ROUTE_FOR: prop:Econstraints.C2
EDGE: review:two-lines | external:HRTSym-DEVIATIONS#R-4 | (2,2) configuration as Theorem A with F={0,1}
EDGE: prop:Ebasic.ii | external:HRTSym-DEVIATIONS#R-4 | four points of E give a dependent system
EDGE: sec1#tfshift | external:HRTSym-DEVIATIONS#R-4 | covariance of shifts under chirp, dilation and Fourier
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.s5_lineCondC2
LEAN_NOTE: -
NOTE: Approved project route R-4 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: review:extensions.ae-independent#r5
KIND: route
TITLE: R-5: a.e. independence by Tonelli recursion
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L342-L344
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-5
CONTRACT_ID: route.R-5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero
SOURCE_QUANTIFIERS: for all g; a.e. mu in (R^2)^4
SOURCE_CONCLUSION: the indexed family (pi(mu_i)g)_{i=1..4} is linearly independent for Lebesgue-a.e. mu in (R^2)^4 (hence mu_i distinct); the exceptional set may depend on g (frozen form: Fin 4 -> R x R; printed statement says G(g,Lambda))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5#tfshift-continuous, sec1#tfshift
ROUTES: -
ROUTE_FOR: review:extensions.ae-independent
EDGE: sec5#tfshift-continuous | external:HRTSym-DEVIATIONS#R-5 | closed dependence slices
EDGE: sec1#tfshift | external:HRTSym-DEVIATIONS#R-5 | vertical-line independence of shifts
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.w8_ae_step
LEAN_NOTE: in thmC_ae_linearIndependent_of_measure_zero; its measure-zero hypothesis is not used
NOTE: Approved project route R-5 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: review:real#r6
KIND: route
TITLE: R-6: Corollary B degenerate cases via Theorem 3.1 and periodicity
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real@L289-L296
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-6
CONTRACT_ID: route.R-6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R) real-valued, g != 0; Lambda~={(0,0),(0,1),(s,0),(a,b)} four distinct points with abs != 0
SOURCE_QUANTIFIERS: forall real nonzero g; forall a,b,s real with abs != 0 (four distinct points)
SOURCE_CONCLUSION: G(g,Lambda~) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:32, sec1#tfshift, review:real#conjugate-eliminate
ROUTES: -
ROUTE_FOR: review:real
EDGE: thm:32 | external:HRTSym-DEVIATIONS#R-6 | five-point relation is excluded by Theorem 3.1
EDGE: sec1#tfshift | external:HRTSym-DEVIATIONS#R-6 | T_s g = c g forces the modulus of g to be s-periodic
EDGE: review:real#conjugate-eliminate | external:HRTSym-DEVIATIONS#R-6 | main case: conjugate, reflect and subtract to get the five-point dependence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.corB_of_thm31
LEAN_NOTE: -
NOTE: Approved project route R-6 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: subsec3.3#choose-n#r7
KIND: route
TITLE: R-7: Choice of n by continuity and dense forward orbit
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
PROOF_SOURCE: external:HRTSym-DEVIATIONS#R-7
CONTRACT_ID: route.R-7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v irrational (1/v irrational); F_n(t)={-t-theta'/v+n/v} measure preserving; S positive measure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: exists n'>theta'+v with ∣S cap F_{n'}^{-1}(S)∣>0; F:=F_{n'}, A:=S cap F^{-1}S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#Q-polar, sec2#good-set
ROUTES: -
ROUTE_FOR: subsec3.3#choose-n
EDGE: subsec3.3#Q-polar | external:HRTSym-DEVIATIONS#R-7 | conjugate pairing parameter
EDGE: sec2#good-set | external:HRTSym-DEVIATIONS#R-7 | positive-measure set S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRTSym.ta1_pair_param
LEAN_NOTE: with ta1_psi_open, ta1_forward_dense
NOTE: Approved project route R-7 (docs/approvals/2026-12-21-routes-proposal.md; docs/DEVIATIONS.md); not the printed source proof.

NODE: review:two-lines#printed
KIND: route
TITLE: Printed proof: Theorem A: two parallel lines with commensurable spacings
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:two-lines@L235-L243
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1586
CONTRACT_ID: paper.thmA.route-printed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F subset Z finite nonempty; a != 0; b1,b2 real distinct; 0!=g in L^2(R); Lambda={(0,k):k in F} cup {(a,b1),(a,b2)}
SOURCE_QUANTIFIERS: forall F, a, b1, b2, g
SOURCE_CONCLUSION: G(g,Lambda) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#shear
ROUTES: -
ROUTE_FOR: review:two-lines
EDGE: sec4#shear | source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581 | reduces general (a,b1,b2) to the symmetric case and delivers the full statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-2
NOTE: The printed source proof of review:two-lines, modeled as a route beside the approved project route R-2.

NODE: prop:Ebasic.i#bounded#printed
KIND: route
TITLE: Printed proof: E is bounded (Okoudjou-Heil-Sherwood extension principle Corollary 2)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
CONTRACT_ID: paper.propEbasic.i.bounded.route-printed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero; Lambda_3 subset R^2 with exactly three distinct points
SOURCE_QUANTIFIERS: g, Lambda_3
SOURCE_CONCLUSION: E(g,Lambda_3) is bounded
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:okoudjou2019.cor2, def:E
ROUTES: -
ROUTE_FOR: prop:Ebasic.i#bounded
EDGE: ext:okoudjou2019.cor2 | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638 | cited for boundedness
EDGE: def:E | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638 | boundedness is of the set E
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-3
NOTE: The printed source proof of prop:Ebasic.i#bounded, modeled as a route beside the approved project route R-3.

NODE: prop:Econstraints.C1#printed
KIND: route
TITLE: Printed proof: (C1) every line meets E in at most three points
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1659-L1659
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
CONTRACT_ID: paper.propEconstraints.C1.route-printed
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
ROUTE_FOR: prop:Econstraints.C1
EDGE: ext:heil1996 | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1667 | four collinear points generate an independent Gabor system
EDGE: prop:Ebasic.ii | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1669-L1670 | four points of E would give a dependent system, contradiction
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-4
NOTE: The printed source proof of prop:Econstraints.C1, modeled as a route beside the approved project route R-4.

NODE: prop:Econstraints.C2#printed
KIND: route
TITLE: Printed proof: (C2) for each direction at most one line contains two or more points of E
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1660-L1661
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
CONTRACT_ID: paper.propEconstraints.C2.route-printed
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
ROUTE_FOR: prop:Econstraints.C2
EDGE: ext:demeter2012 | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1667-L1668 | two distinct parallel lines with two points each form a (2,2) configuration with independent Gabor system
EDGE: prop:Ebasic.ii | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1669-L1670 | such four points of E would give a dependent system, contradiction
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-4
NOTE: The printed source proof of prop:Econstraints.C2, modeled as a route beside the approved project route R-4.

NODE: review:extensions.ae-independent#printed
KIND: route
TITLE: Printed proof: Theorem C(5): G(g,Lambda) independent for a.e. ordered four-point configuration
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC@L342-L344
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae@L1764-L1788
CONTRACT_ID: paper.thmC.aeIndependent.route-printed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L2(R) nonzero
SOURCE_QUANTIFIERS: for all g; a.e. mu in (R^2)^4
SOURCE_CONCLUSION: the indexed family (pi(mu_i)g)_{i=1..4} is linearly independent for Lebesgue-a.e. mu in (R^2)^4 (hence mu_i distinct); the exceptional set may depend on g (frozen form: Fin 4 -> R x R; printed statement says G(g,Lambda))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:extensions.ae-independent#tonelli, review:extensions.ae-independent#gram-closed
ROUTES: -
ROUTE_FOR: review:extensions.ae-independent
EDGE: review:extensions.ae-independent#tonelli | source/arxiv-2607.26878v2-Revision.tex#ae@L1782-L1788 | volume of D_g zero; complement is independent configurations via Gram criterion
EDGE: review:extensions.ae-independent#gram-closed | source/arxiv-2607.26878v2-Revision.tex#ae@L1772-L1773 | the complement of D_g consists of independent tuples by the Gram criterion ('D_g records linear dependence'); invoked at the conclusion, not only for measurability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-5
NOTE: The printed source proof of review:extensions.ae-independent, modeled as a route beside the approved project route R-5.

NODE: review:real#printed
KIND: route
TITLE: Printed proof: Corollary B: real-valued four-point systems are linearly independent
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real@L289-L296
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201
CONTRACT_ID: paper.corB.route-printed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g in L^2(R) real-valued, g != 0; Lambda~={(0,0),(0,1),(s,0),(a,b)} four distinct points with abs != 0
SOURCE_QUANTIFIERS: forall real nonzero g; forall a,b,s real with abs != 0 (four distinct points)
SOURCE_CONCLUSION: G(g,Lambda~) linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: review:real#coefficient-normalization
ROUTES: -
ROUTE_FOR: review:real
EDGE: review:real#coefficient-normalization | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1194-L1195 | nontriviality of the dependence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-6
NOTE: The printed source proof of review:real, modeled as a route beside the approved project route R-6.

NODE: subsec3.3#choose-n#printed
KIND: route
TITLE: Printed proof: Mean-ergodic choice of n' with ∣S cap F^{-1}S∣>0, n'>theta'+v
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
CONTRACT_ID: B.subsec33.choosen.route-printed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v irrational (1/v irrational); F_n(t)={-t-theta'/v+n/v} measure preserving; S positive measure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: exists n'>theta'+v with ∣S cap F_{n'}^{-1}(S)∣>0; F:=F_{n'}, A:=S cap F^{-1}S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:mean-ergodic
ROUTES: -
ROUTE_FOR: subsec3.3#choose-n
EDGE: ext:mean-ergodic | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L997-L1004 | Cesaro averages of ∣S cap F_n^{-1}(S)∣ tend to ∣S∣^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: R-7
NOTE: The printed source proof of subsec3.3#choose-n, modeled as a route beside the approved project route R-7.

## Append-only structural amendments

AMEND: AMEND-R2
TARGET: review:two-lines
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: review:two-lines#r2
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:two-lines#r2 | external:HRTSym-DEVIATIONS#R-2 | approved route R-2: Linnell-free proof of Theorem A
NOTE: Attach project route R-2 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R3
TARGET: prop:Ebasic.i#bounded
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: prop:Ebasic.i#bounded#r3
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Ebasic.i#bounded#r3 | external:HRTSym-DEVIATIONS#R-3 | approved route R-3: Boundedness from vanishing of the STFT at infinity
NOTE: Attach project route R-3 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R4-C1
TARGET: prop:Econstraints.C1
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: prop:Econstraints.C1#r4
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Econstraints.C1#r4 | external:HRTSym-DEVIATIONS#R-4 | approved route R-4: (C1) by unitary reduction to modulations or translations
NOTE: Attach project route R-4 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R4-C2
TARGET: prop:Econstraints.C2
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: prop:Econstraints.C2#r4
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Econstraints.C2#r4 | external:HRTSym-DEVIATIONS#R-4 | approved route R-4: (C2) from Theorem A after normalizing the lines
NOTE: Attach project route R-4 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R5
TARGET: review:extensions.ae-independent
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: review:extensions.ae-independent#r5
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:extensions.ae-independent#r5 | external:HRTSym-DEVIATIONS#R-5 | approved route R-5: a.e. independence by Tonelli recursion
NOTE: Attach project route R-5 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R6
TARGET: review:real
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: review:real#r6
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:real#r6 | external:HRTSym-DEVIATIONS#R-6 | approved route R-6: Corollary B degenerate cases via Theorem 3.1 and periodicity
NOTE: Attach project route R-6 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-R7
TARGET: subsec3.3#choose-n
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: -
ADD_ROUTES: subsec3.3#choose-n#r7
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: subsec3.3#choose-n#r7 | external:HRTSym-DEVIATIONS#R-7 | approved route R-7: Choice of n by continuity and dense forward orbit
NOTE: Attach project route R-7 to its owner; the prerequisites used only by the printed proof are moved to the owner's #printed route (AMEND-P1..P7).

AMEND: AMEND-P1
TARGET: review:two-lines
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: sec4#shear
ADD_ROUTES: review:two-lines#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:two-lines#printed | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1586 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P2
TARGET: prop:Ebasic.i#bounded
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: ext:okoudjou2019.cor2
ADD_ROUTES: prop:Ebasic.i#bounded#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Ebasic.i#bounded#printed | source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P3
TARGET: prop:Econstraints.C1
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: ext:heil1996
ADD_ROUTES: prop:Econstraints.C1#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Econstraints.C1#printed | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P4
TARGET: prop:Econstraints.C2
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: ext:demeter2012
ADD_ROUTES: prop:Econstraints.C2#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: prop:Econstraints.C2#printed | source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P5
TARGET: review:extensions.ae-independent
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: review:extensions.ae-independent#tonelli, review:extensions.ae-independent#gram-closed
ADD_ROUTES: review:extensions.ae-independent#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:extensions.ae-independent#printed | source/arxiv-2607.26878v2-Revision.tex#ae@L1764-L1788 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P6
TARGET: review:real
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: review:real#coefficient-normalization
ADD_ROUTES: review:real#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: review:real#printed | source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-P7
TARGET: subsec3.3#choose-n
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: ext:mean-ergodic
ADD_ROUTES: subsec3.3#choose-n#printed
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: subsec3.3#choose-n#printed | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010 | printed source proof
NOTE: DEPS are conjunctive: move the printed-proof-only prerequisites to the printed route so that either route suffices (graph-review-6).

AMEND: AMEND-R6-CE
TARGET: review:real#conjugate-eliminate
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: -
DROP_DEPS: review:real#coefficient-normalization
ADD_ROUTES: -
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
NOTE: Under R-6 the nonzero coefficient is a case assumption, not a prerequisite; the printed route keeps the coefficient-normalization node.

AMEND: AMEND-R2-V1
TARGET: sec4#good-set
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: lem:vanish#nonzero-PQ
DROP_DEPS: lem:vanish
ADD_ROUTES: -
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1400 | P_n and Q nonzero exponential polynomials so zero sets are null
NOTE: R-2 replaces Lemma 4.3 by nonvanishing of P_n and Q; the printed proof still consumes lem:vanish through sec4#proof-thmA.

AMEND: AMEND-R2-V2
TARGET: sec4#case2#select
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: lem:vanish#nonzero-PQ
DROP_DEPS: lem:vanish
ADD_ROUTES: -
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | supplies hypothesis P_n not identically 0 of Sec6
NOTE: R-2 replaces Lemma 4.3 by nonvanishing of P_n and Q; the printed proof still consumes lem:vanish through sec4#proof-thmA.

AMEND: AMEND-R2-V3
TARGET: sec4#case3#points
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: lem:vanish#nonzero-PQ
DROP_DEPS: lem:vanish
ADD_ROUTES: -
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | supplies P_n and Q not identically 0 (d1 d2 != 0 is a case premise, discharged by the consumer)
NOTE: R-2 replaces Lemma 4.3 by nonvanishing of P_n and Q; the printed proof still consumes lem:vanish through sec4#proof-thmA.

AMEND: AMEND-R2-V4
TARGET: sec4#case4#R-ratio
AUTHOR: graph-writer-5
REVIEWER: graph-review-6
ADD_DEPS: lem:vanish#nonzero-PQ
DROP_DEPS: lem:vanish
ADD_ROUTES: -
DROP_ROUTES: -
SET_TITLE: -
SET_STATEMENT_SOURCE: -
SET_PROOF_SOURCE: -
SET_CONTRACT_ID: -
SET_CONTRACT_VERSION: -
SET_SOURCE_HYPOTHESES: -
SET_SOURCE_QUANTIFIERS: -
SET_SOURCE_CONCLUSION: -
SET_CONSTANT_SCOPE: -
SET_ROUTE_FOR: -
EDGE: lem:vanish#nonzero-PQ | source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1478-L1480 | Q not identically 0 and abs(R)=abs(Q), so R not identically 0
NOTE: R-2 replaces Lemma 4.3 by nonvanishing of P_n and Q; the printed proof still consumes lem:vanish through sec4#proof-thmA.

## Dashboard

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **196**
* Frozen anchors: **13**
* Versioned statement contracts: **196**
* Total edges: **414**
* Root-closure nodes: **196**
* Dependency leaves in root closure: **29**
* Assumption boundary leaves: **0**
* External boundary leaves: **10**
* Alternative routes: **16**
* Topology review queue: **1**
* Explicit source gaps: **30**
* Coverage items: **230**; excluded: **41**

### Roots

* `review:two-lines` [REVIEWED; frozen] — contract `paper.thmA@1`
* `thm:32` [REVIEWED; frozen] — contract `paper.thm31@1`
* `review:real` [REVIEWED; frozen] — contract `paper.corB@1`
* `sec1#counterexample-configs` [REVIEWED; frozen] — contract `paper.cor.counterexampleConfig@1`
* `review:extensions.compact` [REVIEWED; frozen] — contract `paper.thmC.compact@1`
* `review:extensions.null` [REVIEWED; frozen] — contract `paper.thmC.null@1`
* `review:extensions.dimH` [REVIEWED; frozen] — contract `paper.thmC.dimH@1`
* `review:extensions.totally-disconnected` [REVIEWED; frozen] — contract `paper.thmC.totallyDisconnected@1`
* `review:extensions.ae-independent` [REVIEWED; frozen] — contract `paper.thmC.aeIndependent@1`
* `dz:prop2.1` [REVIEWED; frozen] — contract `dz.prop21@1`
* `Sec6` [REVIEWED; frozen] — contract `paper.lemma41@1`
* `def:E` [REVIEWED; frozen] — contract `paper.def.E@1`
* `sec1#tfshift` [REVIEWED; frozen] — contract `paper.def.pi@1`

### Topology review queue

* `ext:okoudjou2019.thm6` [DISPUTED] — Theorem 6 (okoudjou2019extension)

### Dependency leaves in root closure

* `Sec3#circle-measure-Ca` [REVIEWED] — Preimage measure bound |{t in [0,1]: {sigma(s-at)} in A}| <= C_a|A|, C_a=ceil(a)/a
* `Sec6#factor` [REVIEWED] — Degenerate d=0 case and factorization of P_n in omega=e^{2 pi i a t}
* `dz:prop2.1#eq9` [REVIEWED] — (9): 1/2 <= abs(e(z)-1)/(2 pi abs(z)) < 2 for real abs(z)<1/10
* `dz:prop2.1#log-elem` [REVIEWED] — Elementary: for complex abs(z)<1/10, e^{-O(abs(z)^2)} <= abs((1+z)/e^z) <= e^{O(abs(z)^2)}
* `dz:prop2.1#residue-harmonic` [REVIEWED] — sup_P abs(sum_{M_l^{3/2}<abs(j)<=P, j=r mod M_l} 1/j) = O(M_l^{-3/2})
* `dz:prop2.1#small-j-bound` [REVIEWED] — (1/M) sum_{0<abs(j)<R} 1/abs(j) = O(1) for R<=M^5
* `eq:lambdan` [REVIEWED] — Symmetric family Lambda_n
* `ext:besicovitch1952` [REVIEWED] — Besicovitch subset theorem (compact sets of infinite H^t measure contain compact subsets of positive finite H^t measure)
* `ext:demeter2012` [REVIEWED] — Theorem 1.4 (demeter2012proof)
* `ext:groc2001.metaplectic` [REVIEWED] — Section 9.4 (Groc2001)
* `ext:heil1996` [REVIEWED] — collinear and three-point cases (heil1996linear)
* `ext:linnell1999` [REVIEWED] — main theorem (linnell1999neumann)
* `ext:marstrand1954` [REVIEWED] — Marstrand slicing theorem (existence form)
* `ext:mean-ergodic` [REVIEWED] — von Neumann mean ergodic theorem (-)
* `ext:niven1966` [REVIEWED] — Niven-Zuckerman: basic continued-fraction facts (DZ ref [7])
* `ext:okoudjou2019.cor2` [REVIEWED] — Corollary 2 (okoudjou2019extension)
* `ext:okoudjou2019.thm6` [DISPUTED] — Theorem 6 (okoudjou2019extension)
* `prop2.1#reduce-mod-one` [REVIEWED] — Reduction of the irrational alpha>0 of P to theta={alpha} in (0,1) (convergents, products, separation set)
* `rem:parity#conjugation` [REVIEWED] — Conjugation identity: product for (alpha,x) equals product for (beta,y), y={-x}
* `rem:parity#grid` [REVIEWED] — Separation hypothesis is preserved under x->y={-x}, alpha->beta
* `review:extensions.ae-independent#repeated-null` [REVIEWED] — Triples in R^6 with repeated entries form a Lebesgue-null set
* `review:extensions.dimH#choose-t` [REVIEWED] — If dimH E>1 choose 1<t<dimH E, so H^t(E)=infinity (t<=2)
* `review:real#conjugate-eliminate` [REVIEWED] — Conjugate the relation, reflect b->-b, subtract to get a five-point dependence
* `sec1#counterexample-configs#image` [REVIEWED] — D(Lambda_{alpha,beta}-(alpha,beta/2))={(0,0),(0,1),(1/2,0),(-alpha/2,-beta)} and Corollary B hypotheses (s=1/2, a=-alpha/2, b=-beta, abs≠0, four distinct points)
* `sec1#tfshift` [REVIEWED] — Time shift, modulation and time-frequency shift pi(a,b)=M_b T_a
* `sec2#normalization` [REVIEWED] — Dilation to the normalized configuration Lambda (a,b>0, v=ab)
* `sec2#omega` [REVIEWED] — Invariant full-measure set Omega and positive-measure set A
* `sec4#case-split` [REVIEWED] — Four cases exhaust a,b>0
* `subsec3.3#Q-polar` [REVIEWED] — Polar form of Q with real r1,r2>0

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `ext:besicovitch1952` [REVIEWED] — Besicovitch subset theorem (compact sets of infinite H^t measure contain compact subsets of positive finite H^t measure)
* `ext:demeter2012` [REVIEWED] — Theorem 1.4 (demeter2012proof)
* `ext:groc2001.metaplectic` [REVIEWED] — Section 9.4 (Groc2001)
* `ext:heil1996` [REVIEWED] — collinear and three-point cases (heil1996linear)
* `ext:linnell1999` [REVIEWED] — main theorem (linnell1999neumann)
* `ext:marstrand1954` [REVIEWED] — Marstrand slicing theorem (existence form)
* `ext:mean-ergodic` [REVIEWED] — von Neumann mean ergodic theorem (-)
* `ext:niven1966` [REVIEWED] — Niven-Zuckerman: basic continued-fraction facts (DZ ref [7])
* `ext:okoudjou2019.cor2` [REVIEWED] — Corollary 2 (okoudjou2019extension)
* `ext:okoudjou2019.thm6` [DISPUTED] — Theorem 6 (okoudjou2019extension)

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `def:E#fourth-points` [REVIEWED] — Points of E beyond Lambda_3 are exactly the dependent fourth points
* `dz:eq3` [REVIEWED] — Existence of infinite E and constant D with (3)
* `dz:prop2.1#ai-bound` [REVIEWED] — a_i <~ D M for all i<=k+1
* `dz:prop2.1#assembly` [REVIEWED] — Assembly of (5): prod_{n<=N} abs(e(x)-e(alpha n)) ~_delta 1
* `dz:prop2.1#coprime-perm` [REVIEWED] — gcd(p,N)=1: n -> np mod N permutes residues mod N
* `dz:prop2.1#eq11` [REVIEWED] — (11): (1/M) abs(sum_{n in [1,N], delta>=abs(x-n/N)>=100/N} (n*/N)/(Nx-n)) = O(1)
* `dz:prop2.1#est7` [REVIEWED] — (7): the 200 near factors have product ratio between delta^3 and delta^-1 up to constants
* `dz:prop2.1#exp-sum-bounded` [REVIEWED] — abs(exp(sum_{n in A} z_n)) ~ 1
* `dz:prop2.1#far-part` [REVIEWED] — Far part of the sum in (11) is <~_delta 1
* `dz:prop2.1#log-elem` [REVIEWED] — Elementary: for complex abs(z)<1/10, e^{-O(abs(z)^2)} <= abs((1+z)/e^z) <= e^{O(abs(z)^2)}
* `dz:prop2.1#root-product-size` [REVIEWED] — abs(e(Nx)-1) ~_delta 1
* `eq:ch6_relation` [REVIEWED] — Dependence relation g(t)P_n(t)=g(t-1)Q(t)
* `ext:heil1996` [REVIEWED] — collinear and three-point cases (heil1996linear)
* `ext:okoudjou2019.thm6` [DISPUTED] — Theorem 6 (okoudjou2019extension)
* `prop2.1` [REVIEWED] — P Proposition 2.1 (product estimate; cited from DZ, all indices k in E)
* `prop2.1#reduce-mod-one` [REVIEWED] — Reduction of the irrational alpha>0 of P to theta={alpha} in (0,1) (convergents, products, separation set)
* `prop:Ebasic.iii#cocycle` [REVIEWED] — pi(lambda+nu) is a unimodular multiple of pi(nu)pi(lambda)
* `rem:parity#index-shift` [REVIEWED] — Transfer of the E-condition (3) to beta after index shift and larger D
* `review:extensions.ae-independent#fibre-identity` [REVIEWED] — For non-repeated mu', the fibre (D_g)_{mu'} equals E(g,{mu_1,mu_2,mu_3})
* `review:real#coefficient-normalization` [REVIEWED] — Dependence relation among four points has coefficient of T_s g nonzero (restriction principle)
* `sec1#counterexample-configs#dilation-covariance` [REVIEWED] — Unitary dilation U with U pi(a,b) U^-1 proportional to pi(a/2,2b)
* `sec1#counterexample-configs#image` [REVIEWED] — D(Lambda_{alpha,beta}-(alpha,beta/2))={(0,0),(0,1),(1/2,0),(-alpha/2,-beta)} and Corollary B hypotheses (s=1/2, a=-alpha/2, b=-beta, abs≠0, four distinct points)
* `sec1#counterexample-configs#translation` [REVIEWED] — Translating a configuration preserves independence with the same window
* `sec2#cf-setup` [REVIEWED] — Continued-fraction setup: convergents, E, D, M_k, N(alpha)
* `sec2#relation-coeffs-nonzero` [REVIEWED] — All five coefficients c1,c2,c3,d1,d2 are nonzero
* `sec2#relation-derive` [REVIEWED] — Linear dependence of G(g,Lambda) yields the two-term recurrence
* `sec5#tfshift-continuous` [REVIEWED] — lambda -> pi(lambda)g is continuous R^2 -> L2(R)
* `thm:32` [REVIEWED] — Theorem 3.1: symmetric (3,2) configuration is linearly independent
* `thm:32#case-a-rational` [REVIEWED] — Residual regime R0 (a rational, any b>0, a>0) of Theorem 3.1
* `thm:32#case-split` [REVIEWED] — Case split of the parameters (a,b>0) into the four regimes
<!-- END PROOF DEPGRAPH GENERATED -->
