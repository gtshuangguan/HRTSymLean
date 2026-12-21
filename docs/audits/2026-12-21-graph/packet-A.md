# Packet A (slice-A) — P lines L368-L840 (Section 2 + Lemma Sec3)

Corpus path P = source/arxiv-2607.26878v2-Revision.tex
Extractor: slice-A. All nodes TOPOLOGY_STATUS: PROPOSED. Cross-slice IDs referenced (owned elsewhere): dz:prop2.1, dz:eq1, dz:eq2, dz:eq3 (slice D); ext:demeter2012, ext:heil1996, ext:linnell1999 (external).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the derivation of the relation from a nontrivial dependence (grouping the five atoms by time shift 0 and 1 and rearranging) is stated as "The following relation holds" with no proof. Also the sign/placement of the constant term c1 and the roles of P,Q are not derived.

NODE: sec2#relation-coeffs-nonzero
KIND: application
TITLE: All five coefficients c1,c2,c3,d1,d2 are nonzero
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
CONTRACT_ID: S2.relationNonzero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: relation of sec2#relation-derive holds; G(g,.) of the equally spaced collinear (2,2) and (1,3) configurations are already known to be linearly independent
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the case-by-case reduction (which vanishing coefficient yields which (2,2) or (1,3) collinear equally spaced configuration, and the exact hypotheses of heil1996/linnell1999 used) is a single sentence. Cross-slice: lem:vanish (slice B, L1370) treats vanishing coefficients for the extended polynomial P_n; record only, no edge.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Labeled display reused throughout Sections 3-4 (eq:ch4_ab_modulus takes moduli of it; slice B).

NODE: sec2#omega
KIND: step
TITLE: Invariant full-measure set Omega and positive-measure set A
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
CONTRACT_ID: S2.omegaA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: relation sec2#relation holds off a null set N_0; P,Q are nonzero exponential polynomials (so have null zero sets); g nonzero in L2(R)
SOURCE_QUANTIFIERS: N_0 enlarged to contain zeros of P and Q; Omega=R minus union over m in Z of (N_0+m); then A
SOURCE_CONCLUSION: Omega has full measure and is Z-invariant; on Omega the recurrence holds and P,Q != 0; g(t)=0 iff g(t-1)=0 on Omega; {t in Omega: g(t)!=0} is Z-invariant; A={t in Omega cap [0,1]: g(t)!=0} has positive measure
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430 | N_0 is the exceptional set of the relation and P,Q nonvanishing is taken from the relation with nonzero coefficients
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standard facts named, not nodes: zeros of a nonzero exponential polynomial are a null set (analytic zeros); countable union of null sets is null. Positivity of |A| uses g!=0 in L2 and Z-invariance (unstated one-line pigeonhole over integer translates).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Egorov theorem named (not a node). Cross-slice: consumed in subsec3.x and Sec6-based proofs (slice B) and by rem:sequence.

NODE: sec2#good-set
KIND: claim
TITLE: Good set S: S+Z in Omega and nonvanishing of g,P,Q along orbits
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L409-L462
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L409-L462
CONTRACT_ID: S2.goodSet
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sec2#omega, eq:L2decay constructions; g nonzero in L2(R); G(g,Lambda) dependent with recurrence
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
EDGE: eq:L2decay | source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L443-L452 | the good set S is the Egorov set on which decay is uniform
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Packages the facts about Omega, A, S used later as "S as constructed in Section 2" (L850). Both eq:L2decay and sec2#good-set are canonical; slice B may depend on either.

NODE: sec2#cf-setup
KIND: definition
TITLE: Continued-fraction setup: convergents, E, D, M_k, N(alpha)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L497
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L497
CONTRACT_ID: S2.cfSetup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational; p_k/N_k regular continued fraction convergents of alpha; N_k<=N_{k+1}
SOURCE_QUANTIFIERS: fix alpha; then choose infinite E subset N and D=D(alpha)>0; discard finitely many indices (N_k>100); then k in E and 0<delta<1/100
SOURCE_CONCLUSION: facts p_kN_{k-1}-p_{k-1}N_k=(-1)^{k-1} and |alpha-p_k/N_k|<=1/(N_kN_{k+1}); E infinite and D with N_k/N_{k+1}<=D min_{1<=j<=k}N_j/N_{j+1} for k in E; N_k>100 on E; 1/M_k:=N_k^2|alpha-p_k/N_k|; N(alpha)={N_k:k in E}
CONSTANT_SCOPE: E and D depend only on alpha; fixed once (witness choice) before epsilon, delta, N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, dz:eq2, dz:eq3
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L475-L478 | approximation bound ∣alpha-p_k/N_k∣<=1/(N_kN_{k+1}) is DZ eq (1)
EDGE: dz:eq2 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L474-L476 | determinant identity is DZ eq (2)
EDGE: dz:eq3 | source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L480-L486 | existence of infinite E and constant D with the ratio condition is DZ eq (3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: this is "recalled" from DZ, not reproved. DZ states these for 0<alpha<1; P uses them for alpha=a>0 irrational (denominators N_k are unchanged by integer shift; p_k shifts accordingly). Uses only N_k<=N_{k+1}. The choice of E,D is a nonconstructive witness; "discarding finitely many indices" keeps (3) for the remaining k since the min is over all j<=k.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Brief assertion: the min over j<=k now includes at most a bounded number of extra/missing initial ratios (1 or two inserted terms), so D only changes by a bounded factor; this detail is not spelled out. Treated as a step because it is the E-membership hypothesis needed to invoke dz:prop2.1 for beta (witness choice of larger D).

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
DEPS: rem:parity#beta-cf
ROUTES: -
ROUTE_FOR: -
EDGE: rem:parity#beta-cf | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538 | uses e^{2 pi i beta n} = conj of e^{2 pi i alpha n} because beta=-alpha mod 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Complex conjugation: |z-w|=|conj z - conj w|, e^{-2 pi i x}=e^{2 pi i y}.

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
DEPS: rem:parity#beta-cf
ROUTES: -
ROUTE_FOR: -
EDGE: rem:parity#beta-cf | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545 | <y-n beta>=<x-n alpha> needs beta=-alpha mod 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Routine but explicitly stated and needed to apply the odd-index estimate to y.

NODE: rem:parity
KIND: claim
TITLE: Prop 2.1 holds also for even indices (parity transfer)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
CONTRACT_ID: S2.parity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational; E,D as in sec2#cf-setup; k in E even; N=N_k>100; 0<delta<1/100; x in [0,1] with min{<x>/N,<x-n alpha>,<x-n/N>:1<=n<=N}>=delta/N
SOURCE_QUANTIFIERS: alpha, E,D, then k in E (even), delta, x
SOURCE_CONCLUSION: prod_{n=1}^N |e^{2 pi i x}-e^{2 pi i alpha n}| ~_delta 1 with constants independent of N
CONSTANT_SCOPE: constants depend only on delta (and alpha, D), not on N,k,x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1, rem:parity#beta-cf, rem:parity#index-shift, rem:parity#conjugation, rem:parity#grid
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1 | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L544-L546 | the odd-index estimate is applied to beta and y
EDGE: rem:parity#beta-cf | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522 | beta has the denominators of alpha with opposite parity so even k becomes odd
EDGE: rem:parity#index-shift | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528 | E-condition transfers so the odd-index proposition applies at the shifted index
EDGE: rem:parity#conjugation | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538 | reduces the product for alpha to that for beta
EDGE: rem:parity#grid | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545 | separation hypothesis for y holds
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Anchor-consumption: dz:prop2.1 is the frozen DZ statement for odd k and 0<alpha<1. The remark never states its own conclusion explicitly; statement fields are reconstructed from "Applying the odd-index estimate to beta proves the required estimate for even indices".

NODE: prop2.1
KIND: proposition
TITLE: P Proposition 2.1 (product estimate; cited from DZ, all indices k in E)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
CONTRACT_ID: S2.prop21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational with E,D as in sec2#cf-setup; k in E; N=N_k>100; p=p_k; M=M_k; 0<delta<1/100; x in [0,1] with min{<x>/N,<x-n alpha>,<x-n/N>:1<=n<=N}>=delta/N
SOURCE_QUANTIFIERS: alpha, (E,D), then k in E, delta, x
SOURCE_CONCLUSION: prod_{n=1}^N |e^{2 pi i x}-e^{2 pi i alpha n}| ~_delta 1 (two-sided bound with constants depending on delta, alpha, D but not on N,k,x)
CONSTANT_SCOPE: implicit constants depend on delta and the fixed data of alpha (E,D) only; independent of N (DZ Remark 2.2)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1, rem:parity, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1 | source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507 | DZ Proposition 2.1 gives the odd-index case
EDGE: rem:parity | source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547 | P states the proposition for all k in E; even indices are obtained via the parity remark
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507 | N_k,p_k,M_k,E,D are those of the continued-fraction setup
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: P cites DZ Prop 2.1 but states it without oddness; the even case is justified only by rem:parity. DZ states it for 0<alpha<1; P applies it with alpha=a>0 (reduction mod 1 implicit).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: Sec3#circle-measure-Ca, Sec3#factorization
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-measure-Ca | source/arxiv-2607.26878v2-Revision.tex#Sec3@L649-L665 | transfers the measure bound for B-tilde through t->{+-(s_j-at)} with factor C_a each (two sets give 2 C_a)
EDGE: Sec3#factorization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L602-L610 | rho_j=e^{2 pi i s_j} is a root from the factorization
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound plus |{u in [0,1]:<u-x><r}|=2r (r<1/2) (named). The two level-sets for each m (u-ma and u-m/N) give 4 delta/N per m.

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
DEPS: Sec3#circle-bad-sets, Sec3#factorization
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-bad-sets | source/arxiv-2607.26878v2-Revision.tex#Sec3@L666-L668 | t outside B_{delta,j,N} means exactly that u and v are outside B-tilde, i.e. satisfy the separation condition
EDGE: Sec3#factorization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L602-L610 | rewrites each factor with the root rho_j of modulus one
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source writes the first identity in form |e^{2 pi i a k}-e^{2 pi i {s_j-at}}| (L606-L610) and the second via v (L670-L675); uses |e^{-2 pi i (s_j-at)}|=1 and the symmetry t->-t, n->-n. The backward case uses u replaced by v with n<-->-n.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
SOURCE_CONCLUSION: phi_j is C^1 and 1-periodic on R; L_j=||phi_j||_inf<=2 pi/|1-|rho_j||; I_j=int_0^1 phi_j; |a-p/N|<=1/(N N_{k+1})<=1/N^2 and gcd(p,N)=1
CONSTANT_SCOPE: L_j, I_j depend only on rho_j; no dependence on N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#cf-setup, Sec3#factorization
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L698-L706 | approximation bound ∣a-p_k/N_k∣<=1/(N_kN_{k+1}) and N_k<=N_{k+1} give 1/N^2; coprimality of convergent numerators and denominators
EDGE: Sec3#factorization | source/arxiv-2607.26878v2-Revision.tex#Sec3@L687-L692 | rho_j is a root from the factorization
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: gcd(p_k,N_k)=1 follows from the determinant identity (cf-setup) — asserted. Differentiability of phi_j: |e^{2 pi i x}-rho_j| >= ||rho_j|-1| > 0.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: Sec3#circle-bad-sets
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#circle-bad-sets | source/arxiv-2607.26878v2-Revision.tex#Sec3@L774-L781 | union bound over ∣J_1∣<=2 bad sets of measure at most 12 C_a delta each
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Dependence of p_1^{(j)},p_2^{(j)} on delta (hence epsilon) is what makes C_1,C_2 depend on epsilon; delta fixed before N.

NODE: Sec3
KIND: lemma
TITLE: Lemma 2.4 (Sec3): uniform ratio bound for P along forward and backward orbits
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L586-L835
CONTRACT_ID: S2.Sec3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a not in Q; P as in eq:ch3_relation; N(a) subset N the infinite set of denominators N_k, k in E, N_k>100 (from Prop 2.1)
SOURCE_QUANTIFIERS: a; then epsilon in (0,1/2); then constants C_1,C_2>0; then for each N in N(a) a set P(N) subset [0,1]; then all t_0,t_1 in P(N)
SOURCE_CONCLUSION: exist C_1,C_2>0 depending only on epsilon,c_1,c_2,c_3,a (not N), and for each N in N(a) a set P(N) subset [0,1] with |P(N)|>=1-epsilon such that for all N in N(a), t_0,t_1 in P(N): C_2 <= prod_{n=-N}^{-1}|P(t_1+n)| / prod_{n=1}^N|P(t_0+n)| <= C_1
CONSTANT_SCOPE: C_1,C_2 depend only on epsilon,c_1,c_2,c_3,a and precede N; P(N) may depend on N
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3#combine-delta, Sec3#combine-constants, sec2#relation, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3#combine-delta | source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781 | supplies the sets P(N) and the bound ∣P(N)∣>=1-epsilon
EDGE: Sec3#combine-constants | source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834 | supplies C_1,C_2 and the two-sided bound for t_0,t_1 in P(N)
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584 | P and its coefficients are those of eq:ch3_relation
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584 | N(a) is the set of denominators defined in the cf-setup
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Relation to Sec6 (owned by slice B): Sec6 (L1253) is stated as "Extension of Lemma Sec3" and is the n=1 instance of the Laurent-polynomial lemma (P_1 = P); its proof (L1308-L1318) re-uses the Sec3 constructions (bad set B_{delta,j,N} with |B|<=12 C_a delta, delta choice with factor d). NOTE ONLY: no edge from Sec6 to Sec3 is added here since this slice cannot see that the Sec6 proof formally invokes the Sec3 STATEMENT rather than its proof constructions; slice B decides. The Sec3 proof uses Prop 2.1 only, not Cor 2.3.

NODE: rem:sequence
KIND: claim
TITLE: Remark: suffices to contradict the decay along a subsequence in N(a)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
CONTRACT_ID: S2.sequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C_1,C_2 independent of N (Sec3); eq:L2decay holds along the full sequence in Z
SOURCE_QUANTIFIERS: subsequence of N(a)
SOURCE_CONCLUSION: it suffices to contradict eq:L2decay along a subsequence of N(a), since eq:L2decay holds along every subsequence
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3, eq:L2decay
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838 | N-independence of C_1,C_2 lets the argument be run along any subsequence
EDGE: eq:L2decay | source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838 | a limit along all integers is a limit along every subsequence of N(a)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in slice B Sections 3.1-3.3 to pass to a subsequence N_l (L902).


# Coverage packet A (slice-A) - P L368-L840

CORPUS: source/arxiv-2607.26878v2-Revision.tex (sha256 01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2)

## Inventory

ITEM: A.s2.intro
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2@L368-L372
DISPOSITION: EXCLUDED
REASON: Section heading and framing paragraph (assume HRT fails, recall DZ); no mathematical content beyond the contradiction hypothesis, which is a premise of sec2#relation-derive.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.config
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L374-L376
DISPOSITION: NODE sec2#normalization
REASON: Lambda_0 definition and ab != 0 assumption; part of the normalization hypotheses.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.reflect
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L376-L377
DISPOSITION: NODE sec2#normalization
REASON: Reflection of time variable / relabeling to get a,b>0.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.dilation
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L377-L380
DISPOSITION: NODE sec2#normalization
REASON: Definition of the unitary dilation D_a.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.dilation-id
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L381-L386
DISPOSITION: NODE sec2#normalization
REASON: Commutation identity D_a M_beta T_alpha = M_{a beta}T_{alpha/a}D_a.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.Lambda
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L388-L398
DISPOSITION: NODE sec2#normalization
REASON: Definition of normalized Lambda, v=ab, renaming of g.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:ch3_relation
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
DISPOSITION: NODE sec2#relation, sec2#relation-derive, sec2#relation-coeffs-nonzero
REASON: Display plus asserted derivation (SOURCE_GAP) and the nonzero-coefficient claim.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.cite-relation
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
DISPOSITION: NODE sec2#relation-coeffs-nonzero
REASON: Citations demeter2012proof, heil1996linear, linnell1999neumann (ext:demeter2012, ext:heil1996, ext:linnell1999).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.omega
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
DISPOSITION: NODE sec2#omega
REASON: N_0, Omega, invariance, g(t)=0 iff g(t-1)=0, positivity of |A|.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.tonelli
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-decay-pointwise@L432-L442
DISPOSITION: NODE sec2#decay-pointwise
REASON: Tonelli identity and pointwise tail decay of H_N on A.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.egorov
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L443-L452
DISPOSITION: NODE eq:L2decay
REASON: Egorov theorem producing S.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:L2decay
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L448-L452
DISPOSITION: NODE eq:L2decay
REASON: Uniform decay display.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.orbit
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L454-L462
DISPOSITION: NODE sec2#good-set
REASON: S+Z in Omega; nonvanishing of g,P,Q along orbits.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.dz-motivation
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2@L463-L466
DISPOSITION: EXCLUDED
REASON: Motivational paragraph announcing the infinite product of |P| along orbits and the two recalled DZ results; no new claim.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.notation
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L469
DISPOSITION: NODE sec2#cf-setup
REASON: Notation {x}, <x>=dist(x,Z).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.cf-facts
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L470-L479
DISPOSITION: NODE sec2#cf-setup
REASON: Determinant identity and approximation bound (DZ eq (1),(2)).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.EDchoice
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L480-L486
DISPOSITION: NODE sec2#cf-setup
REASON: Choice of infinite E and D=D(alpha), DZ eq (3).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.N100
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L487-L488
DISPOSITION: NODE sec2#cf-setup
REASON: Discarding finitely many indices so N_k>100.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.Mk
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L489-L494
DISPOSITION: NODE sec2#cf-setup
REASON: Definition of M_k and N(alpha).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.conv-note
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L495-L497
DISPOSITION: NODE sec2#cf-setup
REASON: Fix k in E and 0<delta<1/100 for the product estimates (standing parameters).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.cite-dz
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L466-L467
DISPOSITION: NODE prop2.1
REASON: Citation of demeter2012proof for the two recalled results (ext:demeter2012 not a graph dependency here; the DZ proposition itself is dz:prop2.1).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: prop2.1
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L507
DISPOSITION: NODE prop2.1
REASON: P statement of DZ Proposition 2.1 (all k in E).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.prop21.cite
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L501
DISPOSITION: NODE prop2.1, dz:prop2.1
REASON: Citation [DZ, Proposition 2.1].
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: rem:parity
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
DISPOSITION: NODE rem:parity
REASON: Parity remark as a whole.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.parity.cf
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522
DISPOSITION: NODE rem:parity#beta-cf
REASON: beta=1-theta continued fraction.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.parity.shift
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528
DISPOSITION: NODE rem:parity#index-shift
REASON: Index shift and transfer of condition (3), D increased.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.parity.conj
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538
DISPOSITION: NODE rem:parity#conjugation
REASON: Conjugation product identity.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.parity.grid
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545
DISPOSITION: NODE rem:parity#grid
REASON: Separation hypothesis preserved; applying odd estimate gives even case.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: coro2.3
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#coro2.3@L553-L561
DISPOSITION: EXCLUDED
REASON: Cor 2.3 of DZ: stated in P (L553) but not consumed by any proof in P (Sec3 proof uses only Prop 2.1; mentions only at L563-L566). Out of scope by author ruling. Search: ref{coro2.3} occurs only at L554,565.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.cite-cor23
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#coro2.3@L553-L553
DISPOSITION: EXCLUDED
REASON: Citation [DZ, Corollary 2.3]; out of scope (see coro2.3).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.s2.transition
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L563-L566
DISPOSITION: EXCLUDED
REASON: Transitional paragraph summarizing the strategy of Sec3 (factor; circle vs off-circle); content is realized by Sec3 steps.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: Sec3
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584
DISPOSITION: NODE Sec3
REASON: Lemma 2.4 statement and the final conclusion.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.fact
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L589-L600
DISPOSITION: NODE Sec3#factorization
REASON: Factorization of P and ratio product formula.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.circle-def
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L602-L610
DISPOSITION: NODE Sec3#circle-reduce, Sec3#circle-bad-sets
REASON: Case |rho_j|=1 and the shift identity.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.circle-badsets
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L611-L637
DISPOSITION: NODE Sec3#circle-bad-sets
REASON: Definitions of B-tilde and B_{delta,j,N}.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.circle-measure
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L638-L665
DISPOSITION: NODE Sec3#circle-bad-sets, Sec3#circle-measure-Ca
REASON: Measure of level sets, union bound, C_a preimage bound.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.circle-apply
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L666-L675
DISPOSITION: NODE Sec3#circle-reduce
REASON: Hypotheses of Prop 2.1 hold for u,v; product rewriting.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:circle-bounds
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:circle-bounds@L676-L684
DISPOSITION: NODE eq:circle-bounds
REASON: Circle-case bound.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.off-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L687-L706
DISPOSITION: NODE Sec3#offcircle-setup
REASON: phi_j, L_j, I_j, |a-p/N|<=1/N^2, gcd.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:riemsum
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemsum@L707-L720
DISPOSITION: NODE eq:riemsum
REASON: Shifted Riemann sum estimate.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:riemansumcomponent
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemansumcomponent@L721-L735
DISPOSITION: NODE eq:riemansumcomponent
REASON: Mean value perturbation estimate.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.off-sum
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743
DISPOSITION: NODE Sec3#offcircle-sum-bound
REASON: Combination into 2L_j bound.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: eq:offcircle-ratio-2
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:offcircle-ratio-2@L744-L758
DISPOSITION: NODE eq:offcircle-ratio-2
REASON: Off-circle ratio bound.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.delta
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781
DISPOSITION: NODE Sec3#combine-delta
REASON: Choice of delta and P(N), measure bound.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.consts
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834
DISPOSITION: NODE Sec3#combine-constants
REASON: Case combination and constants C_1,C_2.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec3.cites
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584
DISPOSITION: NODE Sec3, prop2.1
REASON: Cross-reference to Proposition prop2.1 for the set N(a).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: rem:sequence
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
DISPOSITION: NODE rem:sequence
REASON: Remark on passing to subsequences.
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

ITEM: A.sec2.heading3
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec:3-2config@L842-L842
DISPOSITION: EXCLUDED
REASON: Heading of Section 3, owned by slice B (listed only as range boundary).
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -

## Ambiguities, cross-slice references, suspected source gaps (slice-A)

1. SOURCE_GAP sec2#relation-derive: the recurrence g(t)P(t)=g(t-1)Q(t) is asserted from dependence of G(g,Lambda) with no derivation (L400-L408).
2. SOURCE_GAP sec2#relation-coeffs-nonzero: nonvanishing of all five coefficients is justified in one sentence by the already-resolved (2,2) and equally spaced collinear (1,3) cases (ext:demeter2012, ext:heil1996, ext:linnell1999); the reduction is not spelled out. Cross-slice: slice B lem:vanish (L1370) is the analogous statement for the extended polynomial; recorded only, no edge.
3. prop2.1 (P) is stated without the oddness hypothesis but dz:prop2.1 is odd-k, 0<alpha<1 only; the even case rests solely on rem:parity, and the passage alpha -> {alpha} (alpha>0 arbitrary irrational) is implicit. Edges prop2.1 -> {dz:prop2.1, rem:parity} reflect this. The index-shift step (rem:parity#index-shift) asserts the E-condition transfers with a larger D without computing how the extra/missing initial ratios change the min.
4. Cor 2.3 (coro2.3) is not consumed by any proof (only mentioned at L563-L566); EXCLUDED, no node. If another slice's text uses it, they must add it.
5. Sec3 vs Sec6 (slice B): Sec6 (L1253) is titled "Extension of Lemma Sec3" and its proof re-uses the Sec3 bad-set construction (|B_{delta,j,N}|<=12 C_a delta, L1314); Sec3 is the n=1 instance. NOTE ONLY; no Sec6 -> Sec3 edge invented here. Slice B should decide whether Sec6's proof consumes the Sec3 STATEMENT or only re-runs its constructions (in which case the intermediate nodes Sec3#circle-bad-sets, eq:circle-bounds, eq:offcircle-ratio-2 may be the real prerequisites).
6. Canonical IDs used: sec2#normalization, sec2#relation, sec2#good-set, sec2#cf-setup, prop2.1, rem:parity, Sec3, rem:sequence (extra child IDs created: sec2#relation-derive, sec2#relation-coeffs-nonzero, sec2#omega, sec2#decay-pointwise, eq:L2decay, rem:parity#{beta-cf,index-shift,conjugation,grid}, Sec3#{factorization,circle-measure-Ca,circle-bad-sets,circle-reduce,offcircle-setup,offcircle-sum-bound,combine-delta,combine-constants}, eq:circle-bounds, eq:riemsum, eq:riemansumcomponent, eq:offcircle-ratio-2). eq:L2decay and sec2#good-set are both available to consumers; slice B should cite eq:L2decay for uniform decay and sec2#good-set for S+Z in Omega and nonvanishing.
7. Edges to dz:eq1, dz:eq2, dz:eq3 (slice D) are asserted from sec2#cf-setup; slice D must provide these IDs (D's coverage of DZ eq (1)-(3)). DZ states (1)-(3) for 0<alpha<1; P uses any irrational a>0.
8. In the statement of Sec3 the set N(a) is "produced by Proposition prop2.1" while E,D is chosen in the setup; I depend on sec2#cf-setup for N(a), not on prop2.1 (Sec3 statement itself does not need the estimate). Sec3 reaches prop2.1 via eq:circle-bounds.
9. Quantifier subtlety: Lemma Sec3 gives constants C_1,C_2 independent of N but P(N) dependent on N; epsilon<1/2 in the statement while the proof only needs delta<1/100 (delta=min{1/200,eps/(24 C_a)}). The line ranges are for P at sha256 01e7bf1b....
