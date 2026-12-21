# Packet-B (slice-B): nodes, coverage, notes

PACKET: slice-B; range P L842-L1588; EXTRACTOR tag slice-B. Anchors owned (copied from manifest): thm:32, review:real, review:two-lines, Sec6.
Cross-slice/external IDs referenced but NOT defined here: sec2#normalization, sec2#relation, sec2#good-set, sec2#cf-setup, Sec3, rem:sequence, ext:linnell1999, ext:heil1996, ext:demeter2010, ext:okoudjou2019.thm6, ext:okoudjou2019.cor4, ext:groc2001.metaplectic, ext:mean-ergodic.

## 1. Node blocks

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
DEPS: sec2#normalization, thm:32#case-split, subsec3.1, subsec3.2, subsec3.3, ext:okoudjou2019.thm6
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L851-L860 | theorem is proved for the normalized (a,b>0, dilated) configuration; regimes are stated in normalized a,b,v=ab
EDGE: thm:32#case-split | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860 | the three regimes plus the residual cases exhaust all a,b>0
EDGE: subsec3.1 | source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L886 | regime (1): b rational
EDGE: subsec3.2 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L889-L975 | regime (2): a,b irrational, v rational
EDGE: subsec3.3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L979-L1133 | regime (3): a,b,v irrational
EDGE: ext:okoudjou2019.thm6 | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L858-L860 | cases of the (3,2) configuration settled in the cited paper are used for the residual case a rational
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement prints Lambda where Lambda_0 is meant (Lambda is the normalized configuration of Section 2). FROZEN anchor ThmA 31 identity only.

NODE: thm:32#case-split
KIND: step
TITLE: Case split of the parameters (a,b>0) into the four regimes
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860
CONTRACT_ID: B.thm32.casesplit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b>0, v=ab; regimes: (R0) a rational; (R1) a irrational, b rational; (R2) a,b irrational, v rational; (R3) a,b,v irrational
SOURCE_QUANTIFIERS: forall a,b>0
SOURCE_CONCLUSION: every a,b>0 lies in exactly one of R0,R1,R2,R3 (if a irrational and b irrational then v rational gives R2, else R3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L855-L860 | parameters a,b>0 come from the normalization
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source never states which cases ext:okoudjou2019.thm6 settles; the text lists only regimes (1)-(3) as left open, so the residual case is read as a rational (any b). Wording 'Together with the cases settled in [OP]' (L859). Note sec4#case4 (n=1) would also prove a rational, b irrational; that alternative is not modeled. Exhaustion is elementary logic.

NODE: eq:ch4_ab_modulus
KIND: display
TITLE: Modulus relation ∣P g(t)∣=∣Q g(t-1)∣ on S+Z
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
CONTRACT_ID: B.eq.ch4modulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: recurrence eq:ch3_relation holds at every point of S+Z; S from Section 2
SOURCE_QUANTIFIERS: t in S+Z
SOURCE_CONCLUSION: ∣P(t)g(t)∣=∣Q(t)g(t-1)∣
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2#relation, sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865 | taking moduli of the recurrence
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865 | recurrence holds on S+Z (S+Z subset Omega)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Routine but isolates the exact hypothesis of Linnell's theorem; also reused in sec4#case1.

NODE: subsec3.1
KIND: claim
TITLE: Case a irrational, b rational: linear independence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L870
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L870-L886
CONTRACT_ID: B.subsec31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0!=g in L^2(R); normalized Lambda; b rational (a>0)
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: sec2#relation, sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898 | Q is the two-term factor of the recurrence
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898 | S+Z contains no zero of Q
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: T(t) is introduced but not used later in the proof.

NODE: subsec3.2#select
KIND: step
TITLE: Reverse-Fatou point and residue-class selection
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
CONTRACT_ID: B.subsec32.select
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a irrational; epsilon<∣S∣/2; sets P(N_l) from Sec3 with measure >=1-epsilon, N={N_l}
SOURCE_QUANTIFIERS: fixed epsilon; N enumerated N_l
SOURCE_CONCLUSION: exists t0 in S, infinite L subset N, r in {0..q-1} with t0 in S cap P(N_l), N_l=k_l q+r, k_l->infinity along L
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Sec3, sec2#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L906 | sets P(N_l) of measure >=1-epsilon give ∣S cap P(N_l)∣>=∣S∣-epsilon>0
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L906 | S has positive measure
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L911-L915 | working along a subsequence of N is harmless
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Reverse Fatou (∣limsup A_l∣>=limsup∣A_l∣ on finite measure) and pigeonhole on residues named here; textbook facts.

NODE: subsec3.2#orbit
KIND: step
TITLE: Orbit iteration identities and their product (∣g(t0+N)∣∣g(t0-N-1)∣)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
CONTRACT_ID: B.subsec32.orbit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t0 in S; recurrence modulus holds on S+Z; N=N_l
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: subsec3.2#block-cancel
KIND: step
TITLE: Periodic block cancellation of the Q-quotient
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
CONTRACT_ID: B.subsec32.blockcancel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ∣Q∣ q-periodic; N_l=k_l q+r with r fixed
SOURCE_QUANTIFIERS: l in L
SOURCE_CONCLUSION: prod_{j=0}^{N_l}∣Q(t0+j)∣ / prod_{j=-N_l}^{-1}∣Q(t0+j)∣ = prod_{j=0}^{r}∣Q(t0+j)∣ / prod_{j=-r}^{-1}∣Q(t0+j)∣, positive and independent of l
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: sec2#relation, sec2#good-set, subsec3.2#select, subsec3.2#lower-bound, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L889-L892 | hypothetical dependence relation
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L969-L972 | decay (eq:L2decay) at t0 in S as N_l->infinity
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915 | choice of t0, L, r
EDGE: subsec3.2#lower-bound | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L968 | fixed positive lower bound
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L969-L972 | contradiction along subsequence L suffices
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: sec2#relation
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L981-L987 | coefficients d1,d2 are nonzero (Section 2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Algebraic but its exact form feeds the conjugate identity.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): identification F_n = rotation(1/v)^n composed with F_0 and passage from the mean ergodic theorem to the limit ∣S∣^2 are stated, not derived. Measure preservation of each F_n (reflection plus translation mod 1) is asserted.

NODE: subsec3.3#select-points
KIND: step
TITLE: Reverse-Fatou choice of t0,t1=F(t0),m and infinite N_{t0}
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
CONTRACT_ID: B.subsec33.selectpoints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon<∣A∣/4; sets P(N) from Sec3; G_N=P(N) cap F^{-1}P(N)
SOURCE_QUANTIFIERS: fixed epsilon
SOURCE_CONCLUSION: t0 in A, infinite N_{t0} subset N with t0 in G_N, t1=F(t0) in S, integer m>=0 (m=floor(...)), N>m on N_{t0}; t0,t1 both in P(N)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#choose-n, Sec3
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#choose-n | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1031 | F, A and n'>theta'+v (gives m>=0)
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1017 | P(N) measure >=1-epsilon, so ∣G_N∣>=1-2 epsilon by measure preservation
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Reverse Fatou, floor identity m>=0 are routine; same pattern as subsec3.2#select.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: subsec3.3#Q-polar, subsec3.3#select-points, ext:demeter2010
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#Q-polar | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1049-L1052 | reality of r1,r2 makes ∣r1+r2e^{i phi}∣ even in phi
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1048 | definitions of t1 and m
EDGE: ext:demeter2010 | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L988-L990 | conjugate trick
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: subsec3.3#orbit-identities
KIND: step
TITLE: Orbit identities at t0 and t1 and their product thm2final
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1055-L1095
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1055-L1095
CONTRACT_ID: B.subsec33.orbit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N in N_{t0}, N>m; K=(prod_{j=0}^{m}∣Q(t1+j)∣)^{-1}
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: subsec3.3#boundary-estimate
KIND: step
TITLE: Boundary-factor estimate: lower bound c_* for ∣g(t0+N)∣∣g(t1-N+m-1)∣
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1125
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1125
CONTRACT_ID: B.subsec33.boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ∣∣P∣∣_inf finite; eq:lem-ratio; m fixed
SOURCE_QUANTIFIERS: N in N_{t0}
SOURCE_CONCLUSION: ∣g(t0+N)∣∣g(t1-N+m-1)∣ >= C2∣g(t0-1)∣∣g(t1-1)∣/(K∣∣P∣∣_inf^m ∣P(t0)∣)=:c_*>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: subsec3.3#orbit-identities, subsec3.3#lem-ratio, sec2#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#orbit-identities | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1117 | starting identity thm2final
EDGE: subsec3.3#lem-ratio | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1109-L1116 | ratio >= C2 after separating ∣P(t0)∣
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1126-L1127 | nonvanishing of g,P,Q on S+Z gives c_*>0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Omitted m boundary factors bounded by ∣∣P∣∣_inf^m (m=0 empty product).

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
DEPS: sec2#relation, subsec3.3#boundary-estimate, sec2#good-set, rem:sequence
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L979-L981 | hypothetical dependence relation
EDGE: subsec3.3#boundary-estimate | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1117-L1125 | fixed positive lower bound
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1127-L1131 | decay at t0,t1 in S with m fixed
EDGE: rem:sequence | source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1127-L1131 | contradiction along N_{t0} suffices
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
SOURCE_CONCLUSION: after normalizing, T_s g = c1 g + c2 M_1 g + c3 M_b T_a g with (c2,c3) != (0,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:okoudjou2019.cor4, ext:heil1996, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: ext:okoudjou2019.cor4 | source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1168-L1171 | restriction principle for extension of three-point systems
EDGE: ext:heil1996 | source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1171-L1174 | independence of three distinct time-frequency shifts
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1171-L1174 | three-point (collinear) independence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): proof text L1194 assumes nonzero c1,c2,c3, whereas the discussion only justifies a nonzero coefficient for T_s g; only (c2,c3)!=(0,0) is needed for nontriviality of the five-point relation. The three-point independence needed (g, M_1 g, M_b T_a g without the T_s g term) is cited, not proved.

NODE: review:real#conjugate-eliminate
KIND: step
TITLE: Conjugate the relation, reflect b->-b, subtract to get a five-point dependence
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1195-L1200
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses that complex conjugation fixes T_s g and real g, and sends M_b T_a g to M_{-b} T_a g.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: eq:lambdan, sec2#normalization
ROUTES: -
ROUTE_FOR: -
EDGE: eq:lambdan | source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1233 | configuration being normalized
EDGE: sec2#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1239 | same reflection and dilation argument as Section 2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source says 'again'; identical to Section 2 for n=1.

NODE: eq:ch6_relation
KIND: display
TITLE: Dependence relation g(t)P_n(t)=g(t-1)Q(t)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
CONTRACT_ID: B.eq.ch6relation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G(g,Lambda^_n) has a nontrivial dependence; coefficients c_{-n..n},d1,d2 not all zero
SOURCE_QUANTIFIERS: a.e. t in R
SOURCE_CONCLUSION: g(t)P_n(t)=g(t-1)Q(t), P_n=sum_{k=-n}^{n} c_k e^{2 pi i k a t}, Q=d1 e^{2 pi i v t}+d2 e^{-2 pi i v t}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#normalization, sec2#relation
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250 | dilated configuration
EDGE: sec2#relation | source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250 | same derivation of the relation from a dependence as in Section 2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Derivation not written; analogous to sec2#relation. Coefficients are only 'not all zero' here (nonvanishing handled by lem:vanish).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: Sec6#factor, Sec3, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#factor | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1311 | roots rho_j and index sets J1,J2
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | construction in the proof of Lemma Sec3 (case ∣rho∣=1, via DZ Prop 2.1) reused verbatim
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1315-L1323 | N(a), E, D from the continued-fraction setup
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cross-slice: depends on internal steps of Sec3's proof (circle case, eq:circle-bounds); slice A may expose them as sub-nodes of Sec3. Edge kept to Sec3.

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
DEPS: Sec6#factor, Sec3, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#factor | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1328 | roots in J2
EDGE: Sec3 | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340 | estimate eq:offcircle-ratio-2 from the proof of Lemma Sec3 (uniform Riemann sums)
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340 | N(a)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cross-slice: eq:offcircle-ratio-2 is a display inside Sec3's proof; slice A may expose it. Edge kept to Sec3.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: Sec6
KIND: lemma
TITLE: Lemma 4.1: product estimates for Laurent polynomials P_n
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1273-L1357
CONTRACT_ID: paper.lemma41
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0 irrational; n>=1; P_n(t)=sum_{k=-n}^{n} c_k e^{2 pi i k a t} not identically 0; N(a) from the continued-fraction setup for any admissible (E,D)
SOURCE_QUANTIFIERS: forall a,n,coefficients with P_n!=0; forall 0<epsilon<1/2; exist C1,C2>0 (dependent on epsilon,a,coefficients); forall N in N(a): exists measurable P_n(N) in [0,1]
SOURCE_CONCLUSION: ∣P_n(N)∣>=1-epsilon and C2 <= prod_{m=-N}^{-1}∣P_n(t1+m)∣ / prod_{m=1}^{N}∣P_n(t0+m)∣ <= C1 for all t0,t1 in P_n(N)
CONSTANT_SCOPE: C1,C2 depend only on epsilon,a,c_k and not on N; may depend on degree (rem:notuniform)
FROZEN_FILE: HRTSym/Frozen/Lemma41.lean
FROZEN_DECL: HRTSym.lemma41
FROZEN_ANCHOR_ID: Lemma41_v1
FROZEN_ABI_SHA256: bb61d429a09f9f20b341930ced564297f0c98631bb254bcc4c402211d425ea21
DEPS: Sec6#assemble, sec2#cf-setup
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6#assemble | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357 | all steps
EDGE: sec2#cf-setup | source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271 | definition of N(a) over all admissible E,D (D-4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: sec2#good-set, eq:ch6_relation, lem:vanish
ROUTES: -
ROUTE_FOR: -
EDGE: sec2#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1405 | construction as in Section 2 (Omega, A, Tonelli, Egorov)
EDGE: eq:ch6_relation | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1401-L1405 | relation replacing eq:ch3_relation
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1396-L1400 | P_n and Q nonzero exponential polynomials so zero sets are null
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: sec4#normalization, subsec3.1#lattice, ext:linnell1999
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#normalization | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1415 | Lambda^_n form
EDGE: subsec3.1#lattice | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1418 | same lattice inclusion argument as Section 3.1, now for 2n+3 points
EDGE: ext:linnell1999 | source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1418-L1420 | Linnell's theorem for full-rank lattices
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source label HRT 'in this case'.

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
DEPS: Sec6, lem:vanish, rem:notuniform, sec4#good-set, subsec3.2#select
ROUTES: -
ROUTE_FOR: -
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | sets P_n(N_l) of measure >=1-epsilon
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | supplies hypothesis P_n not identically 0 of Sec6
EDGE: rem:notuniform | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1426 | P_n may have vanishing coefficients and degree-dependent constants
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1424-L1432 | S of positive measure
EDGE: subsec3.2#select | source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1426-L1432 | point-and-residue subsequence selection from Section 3.2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: subsec3.3#choose-n, subsec3.3#select-points, subsec3.3#conjugate-identity, Sec6, lem:vanish, rem:notuniform, sec4#good-set
ROUTES: -
ROUTE_FOR: -
EDGE: subsec3.3#choose-n | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1458 | measure-preserving map F and A=S cap F^{-1}S depend only on Q
EDGE: subsec3.3#select-points | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469 | same selection with P_n(N) in place of P(N)
EDGE: subsec3.3#conjugate-identity | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1456-L1462 | conjugate identity depends only on the two-term Q
EDGE: Sec6 | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | sets P_n(N) replace P(N)
EDGE: lem:vanish | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | supplies P_n not identically 0 and d1 d2 != 0
EDGE: rem:notuniform | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1455 | vanishing coefficients and degree-dependent constants allowed
EDGE: sec4#good-set | source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1452-L1469 | S and its properties
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sec6 is stated for P_n with k in -n..n; R is a Laurent polynomial of this shape (k=0,1). Frequency a is replaced by 2v.

NODE: sec4#case4#select
KIND: step
TITLE: Case (4): reverse-Fatou/residue selection with sets Q(N_l)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1494-L1503
CONTRACT_ID: B.sec4.case4.select
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a=p/q; sets Q(N) from R-ratio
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: For n=1 this duplicates the residual case a rational of thm:32 (alternative to ext:okoudjou2019.thm6); not modeled as a route.

NODE: sec4#proof-thmA
KIND: claim
TITLE: Linear independence of G(g,Lambda_n) for all n>=1, ab!=0
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lambdan@L1218-L1225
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
DEPS: eq:lambdan, sec4#normalization, eq:ch6_relation, lem:vanish, sec4#good-set, sec4#case-split, sec4#case1, sec4#case2, sec4#case3, sec4#case4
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Subfamily of independent family is independent (standard).

NODE: sec4#shear
KIND: step
TITLE: Shear S_z and metaplectic covariance giving general (a,b1,b2)
STATEMENT_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581
PROOF_SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581
CONTRACT_ID: B.sec4.shear
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a != 0; b1 != b2 real; z=-(b1+b2)/(2a); S_z(x,y)=(x,y+zx)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: S_z fixes the line x=0 pointwise, maps {(a,b1),(a,b2)} to {(a,b),(a,-b)}, b=(b1-b2)/2 != 0; G(g,Lambda) independent iff G(U g,S_z Lambda) independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#subsystem, ext:groc2001.metaplectic
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#subsystem | source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1580 | independence for the sheared configuration
EDGE: ext:groc2001.metaplectic | source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1580-L1581 | shear implemented by a unitary metaplectic operator (chirp) preserving independence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: FROZEN anchor ThmA v1. Proof structure: Lambda_n result -> subsystem -> shear. Statement L235-243 belongs to slice C context; ownership here per brief.

## 2. Coverage items

ITEM: B-thm32-stmt
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#thm:32@L847-L849
DISPOSITION: NODE thm:32
REASON: Theorem 3.1 statement
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec3-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L851-L860
DISPOSITION: NODE thm:32#case-split, thm:32
REASON: regimes (1)-(3) plus cases settled in [OP19]; case split modeled as a step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-ch4-modulus
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
DISPOSITION: NODE eq:ch4_ab_modulus
REASON: reused display (used by 3.2, 3.3, case 4 via analogues)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-okoudjou-thm6
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L858-L860
DISPOSITION: NODE thm:32
REASON: cites ext:okoudjou2019.thm6 for the residual case (edge on thm:32; external node owned elsewhere)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-subsec31
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L886
DISPOSITION: NODE subsec3.1, subsec3.1#lattice
REASON: lattice inclusion plus Linnell
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-linnell-31
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L882-L885
DISPOSITION: NODE subsec3.1
REASON: Linnell edge from subsec3.1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-q-periodic
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898
DISPOSITION: NODE subsec3.2#periodicity
REASON: q-periodicity of |Q|; T(t) unused
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec32-select
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
DISPOSITION: NODE subsec3.2#select
REASON: reverse Fatou and residue selection
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-4.1.2
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
DISPOSITION: NODE subsec3.2#orbit
REASON: eq:4.1.2forward, eq:4.1.2backward, eq:4.1.2backfor
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec32-block
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
DISPOSITION: NODE subsec3.2#block-cancel
REASON: periodic block cancellation
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec32-lower
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L975
DISPOSITION: NODE subsec3.2#lower-bound, subsec3.2
REASON: lower bound c_* and final contradiction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec33-Qpolar
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L981-L990
DISPOSITION: NODE subsec3.3#Q-polar
REASON: polar form; also cites demeter2010 conjugate trick (edge on subsec3.3#conjugate-identity)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-demeter2010
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L988-L990
DISPOSITION: NODE subsec3.3#conjugate-identity
REASON: conjugate trick, ext:demeter2010 edge
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec33-step1a
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
DISPOSITION: NODE subsec3.3#choose-n
REASON: F_n, mean ergodic theorem, choice of n'
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec33-step1b
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
DISPOSITION: NODE subsec3.3#select-points
REASON: G_N, reverse Fatou, t0,t1,m
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-lem-ratio
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041
DISPOSITION: NODE subsec3.3#lem-ratio
REASON: eq:lem-ratio
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec33-conj
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1052
DISPOSITION: NODE subsec3.3#conjugate-identity
REASON: conjugate identity
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-ch5
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch5_forward_g@L1055-L1095
DISPOSITION: NODE subsec3.3#orbit-identities
REASON: eq:ch5_forward_g, eq:ch5_backward_g, thm2final, K
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec33-boundary
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1133
DISPOSITION: NODE subsec3.3#boundary-estimate, subsec3.3
REASON: boundary-factor estimate, c_*, final contradiction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-corB-discussion-scope
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1137-L1167
DISPOSITION: EXCLUDED
REASON: scope remarks (affine symplectic equivalence, metaplectic reduction, U_A); not consumed by the proof of Cor B; Groc citation here is expository
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-corB-discussion-restriction
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1168-L1189
DISPOSITION: NODE review:real#coefficient-normalization, review:real#conjugate-eliminate
REASON: restriction principle discussion, cites Cor 4 and three-point independence
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-okoudjou-cor4
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1168-L1171
DISPOSITION: NODE review:real#coefficient-normalization
REASON: ext:okoudjou2019.cor4 edge
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-corB-stmt
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real@L289-L296
DISPOSITION: NODE review:real
REASON: statement (owned by slice C context; node owned here)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-corB-proof
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201
DISPOSITION: NODE review:real, review:real#conjugate-eliminate
REASON: proof of Corollary B
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec4-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4-intro@L1209-L1217
DISPOSITION: EXCLUDED
REASON: expository overview; content realized by Sec6 and the case proofs
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-lambdan
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lambdan@L1218-L1225
DISPOSITION: NODE eq:lambdan
REASON: Lambda_n
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec4-normalization
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1239
DISPOSITION: NODE sec4#normalization
REASON: reflection, relabeling, dilation D_a, Lambda^_n
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-ch6-relation
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
DISPOSITION: NODE eq:ch6_relation
REASON: dependence relation
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec6-stmt
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271
DISPOSITION: NODE Sec6
REASON: Lemma 4.1 statement
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec6-proof-factor
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1273-L1297
DISPOSITION: NODE Sec6#factor
REASON: d=0 case, factorization, eq:factored
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-factored
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:factored@L1292-L1297
DISPOSITION: NODE Sec6#factor
REASON: eq:factored
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec6-proof-circle
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1323
DISPOSITION: NODE Sec6#circle-roots
REASON: J1 roots, delta, bad sets
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec6-proof-offcircle
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1340
DISPOSITION: NODE Sec6#offcircle-roots
REASON: J2 roots; reuses eq:offcircle-ratio-2 from slice A
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-offcircle-ref
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340
DISPOSITION: NODE Sec6#offcircle-roots
REASON: reference to eq:offcircle-ratio-2 (owned by slice A inside Sec3 proof)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-sec6-proof-assemble
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357
DISPOSITION: NODE Sec6#assemble
REASON: definition of P_n(N), measure bound, product
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-rem-notuniform
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363
DISPOSITION: NODE rem:notuniform
REASON: remark
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-vanish-stmt
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1367-L1374
DISPOSITION: NODE lem:vanish
REASON: Lemma statement; heading Section 4.2 text
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-vanish-proof1
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382
DISPOSITION: NODE lem:vanish#nonzero-PQ
REASON: P_n,Q not identically zero
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-vanish-proof2
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1391
DISPOSITION: NODE lem:vanish#one-coefficient
REASON: lattice and Linnell
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-linnell-vanish
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1386-L1390
DISPOSITION: NODE lem:vanish#one-coefficient
REASON: ext:linnell1999 edge
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1409
DISPOSITION: NODE sec4#good-set, sec4#proof-thmA
REASON: contradiction setup, S construction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case1
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1420
DISPOSITION: NODE sec4#case1
REASON: case (1)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case2
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1422-L1449
DISPOSITION: NODE sec4#case2, sec4#case2#select, sec4#case2#lower-bound
REASON: case (2)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case3
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1451-L1473
DISPOSITION: NODE sec4#case3, sec4#case3#points, sec4#case3#boundary-estimate
REASON: case (3)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-Qratio
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:Qratio@L1486-L1493
DISPOSITION: NODE sec4#case4#R-ratio
REASON: eq:Qratio
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case4-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1503
DISPOSITION: NODE sec4#case4#R-ratio, sec4#case4#select
REASON: R, Sec6 application, selection
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-eq-ch6-backward
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_backward@L1505-L1531
DISPOSITION: NODE sec4#case4#orbit
REASON: eq:ch6_backward and product
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case4-cancel
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1558
DISPOSITION: NODE sec4#case4#P-cancel, sec4#case4#Q-lower
REASON: D_r(t0) and Q-quotient bound
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-case4-final
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1559-L1564
DISPOSITION: NODE sec4#case4
REASON: final contradiction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-exhaust
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case-split@L1565-L1567
DISPOSITION: NODE sec4#case-split, sec4#proof-thmA
REASON: four cases exhaust a,b>0; Lambda_n independent
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-subsystem
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1573
DISPOSITION: NODE sec4#subsystem
REASON: finite F subsystem
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-shear
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581
DISPOSITION: NODE sec4#shear
REASON: shear and metaplectic covariance
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-groc
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1580-L1581
DISPOSITION: NODE sec4#shear
REASON: ext:groc2001.metaplectic edge (cited in P at L1161 only as scope remark)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-thmA-stmt
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:two-lines@L235-L243
DISPOSITION: NODE review:two-lines
REASON: Theorem A statement (context owned by slice C; node owned here)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -

ITEM: B-cite-linnell-thmA
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1418-L1420
DISPOSITION: NODE sec4#case1
REASON: Linnell edge from case (1)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-B
REVIEWER: -


## 3. Ambiguities, cross-slice references, suspected source gaps

1. thm:32 case coverage (SOURCE_GAP, thm:32#case-split): L855-860 lists only regimes (1) a irrational/b rational, (2) a,b irrational/v rational, (3) a,b,v irrational as 'left open' and says the rest is 'settled in' Okoudjou-Pfander 2019 (cited as ext:okoudjou2019.thm6 in the brief). The residual set after the three regimes is a rational (any b). The source never states Thm 6's exact hypotheses (the intro L296ff says the earlier treatment needed arithmetic and in one case real-valued hypotheses), so it is unclear whether Thm 6 covers a rational with b irrational for all complex g. Orchestrator should check ext:okoudjou2019.thm6's statement. Alternative that the source itself supplies (not modeled): sec4#case4 with n=1 proves a rational, b irrational for the five-point Lambda via periodicity of P; and subsec3.1's lattice argument works for any a when b is rational.
2. Theorem 3.1 prints G(g,Lambda) while the hypothesis defines Lambda_0; Lambda is the normalized configuration of Section 2 (sec2#normalization). Frozen anchor identity only.
3. Heading of subsec3.1 assumes a irrational, but its proof never uses it (works for all a>0, b rational). subsec3.2 heading says a,b irrational but proof starts 'Suppose a irrational and v=p/q' (b irrational follows).
4. subsec3.2: T(t)=prod_{j<q}|Q(t+j)| is introduced but never used; eq:q-periodic is stated for |Q| on S+Z.
5. subsec3.3#choose-n (minor SOURCE_GAP): mean ergodic limit |S|^2 for F_n = R^n composed with F_0 and measure preservation of F_n are asserted without derivation; ext:mean-ergodic is the cited external input (not a bibliography entry in P).
6. Cor B (minor SOURCE_GAP): the proof at L1194 assumes nonzero c1,c2,c3 without justification; the discussion (L1168-1176) only justifies a nonzero coefficient for T_s g via three-point independence (ext:heil1996, ext:linnell1999) and cites the restriction principle ext:okoudjou2019.cor4. Only (c2,c3)!=(0,0) is needed. The step review:real#coefficient-normalization models this; its precise reliance on Cor 4 should be checked against that statement.
7. Sec6 cross-slice use: Sec6 reuses the circle-root construction (B_{delta,j,N}, eq:circle-bounds, via DZ Prop 2.1) and the off-circle estimate eq:offcircle-ratio-2, both internal to the proof of Sec3 (slice A). Edges point to Sec3; if slice A exposes sub-nodes (for example Sec3#circle-roots, Sec3#offcircle-ratio), the edges Sec6#circle-roots -> Sec3 and Sec6#offcircle-roots -> Sec3 should be retargeted. Sec6 needs N(a) over all admissible (E,D) (convention D-4) - edge to sec2#cf-setup.
8. Sec6 in case (4) is applied to R(t)=d1 e^{2 pi i (2v) t}+d2 (frequency 2v, a Laurent polynomial with k in {0,1} and n=1), not literally to P_n; Sec6's hypothesis (P_n of the shape sum_{k=-n..n} c_k e^{2 pi i k alpha t}, not identically 0) is met with alpha=2v. Also N(2v) is a different set from N(a); both are instances of the sec2#cf-setup construction for the given frequency.
9. rem:notuniform has no downstream consumer in the source; modeled as consumed by sec4#case2#select and sec4#case3#points (Sec6 applied to P_n with vanishing coefficients, degree-dependent constants for fixed n). Orchestrator may drop those two edges and mark the node unreachable if the policy requires all nodes feed a root.
10. eq:ch6_relation derivation (from a dependence of the dilated Lambda^_n) is not written out; modeled as analogous to sec2#relation (edge). Section 4 treats P_n/Q coefficients as 'not all zero' only; nonvanishing is lem:vanish.
11. sec4#good-set: source says 'construct S as in Section 2'; modeled as a step depending on sec2#good-set plus lem:vanish; the Section 2 proof uses c_i,d_i nonzero by lower-case results ((2,2),(1,3) cases) while Section 4 uses lem:vanish; the Section 2 argument itself needs only P,Q nonzero exponential polynomials.
12. Case (3) in Section 4: 'corrected boundary-factor estimate' (L1465-1469) refers to the m-shifted estimate of subsec3.3#boundary-estimate; Section 4 case (3) doesn't restate the shift m; edges target the Section 3.3 steps.
13. Section 4 final paragraph proves Theorem A in two reductions: subsystem (sec4#subsystem) and shear plus metaplectic covariance (sec4#shear); the 'Reflecting the time variable' reduction to a,b>0 is metaplectic as well but uses only ext-free elementary reflection; if the orchestrator prefers, add edge sec4#normalization -> ext:groc2001.metaplectic (the dilation D_a is unitary metaplectic too). Not modeled.
14. Linter pass: no graph-level cycles found and every node here reaches one of the four owned anchors (checked locally with a script); no check against the real linter was run since the global DEPGRAPH header is not provided.
