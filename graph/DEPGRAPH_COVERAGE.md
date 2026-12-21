# Proof-source coverage manifest — HRTSymLean

CORPUS: source/arxiv-2607.26878v2-Revision.tex sha256:01e7bf1b29b874faa6f18bd5738869cc639aa45aee24fb2eccb2d399899664f2; source/demeter-zaharescu-2012-jmaa.extracted.txt sha256:8c8ab6e56f6119ace34da38cf366ca4d58165a1213878921d0503cba593075ec (text of source/demeter-zaharescu-2012-jmaa.pdf sha256:b9d2e295742ad3d86c1728b1c08d05be8740ec9dd4a703bfec6a496174dedb1b)

## Inventory

ITEM: A.s2.intro
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2@L368-L372
DISPOSITION: EXCLUDED
REASON: Section heading and framing paragraph (assume HRT fails, recall DZ); no mathematical content beyond the contradiction hypothesis, which is a premise of sec2#relation-derive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.config
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L374-L376
DISPOSITION: NODE sec2#normalization
REASON: Lambda_0 definition and ab != 0 assumption; part of the normalization hypotheses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.reflect
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L376-L377
DISPOSITION: NODE sec2#normalization
REASON: Reflection of time variable / relabeling to get a,b>0.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.dilation
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L377-L380
DISPOSITION: NODE sec2#normalization
REASON: Definition of the unitary dilation D_a.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.dilation-id
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L381-L386
DISPOSITION: NODE sec2#normalization
REASON: Commutation identity D_a M_beta T_alpha = M_{a beta}T_{alpha/a}D_a.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.Lambda
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-normalization@L388-L398
DISPOSITION: NODE sec2#normalization
REASON: Definition of normalized Lambda, v=ab, renaming of g.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:ch3_relation
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L400-L408
DISPOSITION: NODE sec2#relation, sec2#relation-derive, sec2#relation-coeffs-nonzero
REASON: Display plus asserted derivation (SOURCE_GAP) and the nonzero-coefficient claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.cite-relation
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch3_relation@L408-L408
DISPOSITION: NODE sec2#relation-coeffs-nonzero
REASON: Citations demeter2012proof, heil1996linear, linnell1999neumann (ext:demeter2012, ext:heil1996, ext:linnell1999).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.omega
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-omega@L409-L430
DISPOSITION: NODE sec2#omega
REASON: N_0, Omega, invariance, g(t)=0 iff g(t-1)=0, positivity of |A|.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.tonelli
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-decay-pointwise@L432-L442
DISPOSITION: NODE sec2#decay-pointwise
REASON: Tonelli identity and pointwise tail decay of H_N on A.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.egorov
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L443-L452
DISPOSITION: NODE eq:L2decay
REASON: Egorov theorem producing S.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:L2decay
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:L2decay@L448-L452
DISPOSITION: NODE eq:L2decay
REASON: Uniform decay display.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.orbit
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-good-set@L454-L462
DISPOSITION: NODE sec2#good-set
REASON: S+Z in Omega; nonvanishing of g,P,Q along orbits.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.dz-motivation
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2@L463-L466
DISPOSITION: EXCLUDED
REASON: Motivational paragraph announcing the infinite product of |P| along orbits and the two recalled DZ results; no new claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.notation
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L468-L469
DISPOSITION: NODE sec2#cf-setup
REASON: Notation {x}, <x>=dist(x,Z).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.cf-facts
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L470-L479
DISPOSITION: NODE sec2#cf-setup
REASON: Determinant identity and approximation bound (DZ eq (1),(2)).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.EDchoice
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L480-L486
DISPOSITION: NODE sec2#cf-setup
REASON: Choice of infinite E and D=D(alpha), DZ eq (3).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.N100
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L487-L488
DISPOSITION: NODE sec2#cf-setup
REASON: Discarding finitely many indices so N_k>100.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.Mk
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L489-L494
DISPOSITION: NODE sec2#cf-setup
REASON: Definition of M_k and N(alpha).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.conv-note
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2-cf-setup@L495-L497
DISPOSITION: NODE sec2#cf-setup
REASON: Fix k in E and 0<delta<1/100 for the product estimates (standing parameters).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.cite-dz
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec2@L464-L464
DISPOSITION: NODE prop2.1
REASON: Citation of demeter2012proof (L464: "we now recall two results from their work": Prop 2.1 and Cor 2.3; Cor 2.3 is EXCLUDED by ruling S-1) ; the DZ proposition itself is dz:prop2.1 (ext:demeter2012 not a graph dependency here).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: prop2.1
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L505
DISPOSITION: NODE prop2.1
REASON: P statement of DZ Proposition 2.1 (all k in E).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.prop21.cite
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#prop2.1@L501-L501
DISPOSITION: NODE prop2.1, dz:prop2.1
REASON: Citation [DZ, Proposition 2.1].
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.prop21.reduce-mod-one
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L512
DISPOSITION: NODE prop2.1#reduce-mod-one
REASON: Implicit reduction of irrational alpha>0 to theta={alpha} in (0,1) (same convergent denominators; products and separation set unchanged); stated only implicitly at L510; proposed by slice-review-A.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: rem:parity
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L508-L547
DISPOSITION: NODE rem:parity
REASON: Parity remark as a whole.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.parity.cf
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L509-L522
DISPOSITION: NODE rem:parity#beta-cf
REASON: beta=1-theta continued fraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.parity.shift
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L519-L528
DISPOSITION: NODE rem:parity#index-shift
REASON: Index shift and transfer of condition (3), D increased.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.parity.conj
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L529-L538
DISPOSITION: NODE rem:parity#conjugation
REASON: Conjugation product identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.parity.grid
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:parity@L539-L545
DISPOSITION: NODE rem:parity#grid
REASON: Separation hypothesis preserved; applying odd estimate gives even case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: coro2.3
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#coro2.3@L553-L561
DISPOSITION: EXCLUDED
REASON: Cor 2.3 of DZ: stated in P (L553) but not consumed by any proof in P (Sec3 proof uses only Prop 2.1; mentions only at L563-L566). Out of scope by author ruling. Search: ref{coro2.3} occurs only at L554,565.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.cite-cor23
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#coro2.3@L553-L553
DISPOSITION: EXCLUDED
REASON: Citation [DZ, Corollary 2.3]; out of scope (see coro2.3).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.s2.transition
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L563-L566
DISPOSITION: EXCLUDED
REASON: Transitional paragraph summarizing the strategy of Sec3 (factor; circle vs off-circle); content is realized by Sec3 steps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: Sec3
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584
DISPOSITION: NODE Sec3
REASON: Lemma 2.4 statement and the final conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.fact
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L589-L600
DISPOSITION: NODE Sec3#factorization
REASON: Factorization of P and ratio product formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.circle-def
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L602-L610
DISPOSITION: NODE Sec3#circle-reduce, Sec3#circle-bad-sets
REASON: Case |rho_j|=1 and the shift identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.circle-badsets
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L611-L637
DISPOSITION: NODE Sec3#circle-bad-sets
REASON: Definitions of B-tilde and B_{delta,j,N}.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.circle-measure
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L638-L665
DISPOSITION: NODE Sec3#circle-bad-sets, Sec3#circle-measure-Ca
REASON: Measure of level sets, union bound, C_a preimage bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.circle-apply
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L666-L675
DISPOSITION: NODE Sec3#circle-reduce
REASON: Hypotheses of Prop 2.1 hold for u,v; product rewriting.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:circle-bounds
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:circle-bounds@L676-L684
DISPOSITION: NODE eq:circle-bounds
REASON: Circle-case bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.off-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L687-L706
DISPOSITION: NODE Sec3#offcircle-setup
REASON: phi_j, L_j, I_j, |a-p/N|<=1/N^2, gcd.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:riemsum
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemsum@L707-L720
DISPOSITION: NODE eq:riemsum
REASON: Shifted Riemann sum estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:riemansumcomponent
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:riemansumcomponent@L721-L735
DISPOSITION: NODE eq:riemansumcomponent
REASON: Mean value perturbation estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.off-sum
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L736-L743
DISPOSITION: NODE Sec3#offcircle-sum-bound
REASON: Combination into 2L_j bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: eq:offcircle-ratio-2
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:offcircle-ratio-2@L744-L758
DISPOSITION: NODE eq:offcircle-ratio-2
REASON: Off-circle ratio bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.delta
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L760-L781
DISPOSITION: NODE Sec3#combine-delta
REASON: Choice of delta and P(N), measure bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.consts
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L782-L834
DISPOSITION: NODE Sec3#combine-constants
REASON: Case combination and constants C_1,C_2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: A.sec3.cites
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec3@L572-L584
DISPOSITION: NODE Sec3, prop2.1
REASON: Cross-reference to Proposition prop2.1 for the set N(a).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: rem:sequence
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sequence@L836-L838
DISPOSITION: NODE rem:sequence
REASON: Remark on passing to subsequences.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-A
REVIEWER: slice-review-A

ITEM: B-thm32-stmt
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#thm:32@L847-L849
DISPOSITION: NODE thm:32
REASON: Theorem 3.1 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec3-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L851-L860
DISPOSITION: NODE thm:32#case-split, thm:32, thm:32#case-a-rational
REASON: regimes (1)-(3) plus cases settled in [OP19]; case split modeled as a step; residual regime R0 (a rational) is read by complement and OP19 coverage of it is unverified (SOURCE_GAP, thm:32#case-a-rational)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-ch4-modulus
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch4_ab_modulus@L861-L865
DISPOSITION: NODE eq:ch4_ab_modulus
REASON: reused display (used by 3.2, 3.3, case 4 via analogues)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-okoudjou-thm6
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-intro@L858-L860
DISPOSITION: NODE thm:32#case-a-rational
REASON: cites ext:okoudjou2019.thm6 for the residual case (edge on thm:32#case-a-rational; external node owned elsewhere)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec4-case1-lattice
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1417
DISPOSITION: NODE sec4#case1#lattice
REASON: Lambda^_n inclusion in Z x (a/q)Z printed directly in case (1). Proposed by slice-review-B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1

ITEM: B-subsec31
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L868-L886
DISPOSITION: NODE subsec3.1, subsec3.1#lattice
REASON: lattice inclusion plus Linnell
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-linnell-31
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec3.1@L882-L885
DISPOSITION: NODE subsec3.1
REASON: Linnell edge from subsec3.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-q-periodic
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:q-periodic@L892-L898
DISPOSITION: NODE subsec3.2#periodicity
REASON: q-periodicity of |Q|; T(t) unused
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec32-select
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L900-L915
DISPOSITION: NODE subsec3.2#select
REASON: reverse Fatou and residue selection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-4.1.2
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:4.1.2forward@L917-L944
DISPOSITION: NODE subsec3.2#orbit
REASON: eq:4.1.2forward, eq:4.1.2backward, eq:4.1.2backfor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec32-block
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L945-L955
DISPOSITION: NODE subsec3.2#block-cancel
REASON: periodic block cancellation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec32-lower
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.2@L956-L975
DISPOSITION: NODE subsec3.2#lower-bound, subsec3.2
REASON: lower bound c_* and final contradiction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec33-Qpolar
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L981-L990
DISPOSITION: NODE subsec3.3#Q-polar
REASON: polar form; also cites demeter2010 conjugate trick (edge on subsec3.3#conjugate-identity)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-demeter2010
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L988-L990
DISPOSITION: EXCLUDED
REASON: attribution of the name "conjugate trick" (demeter2010linear); the identity is proved at L1043-L1052, so ext:demeter2010 is not a dependency
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec33-step1a
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
DISPOSITION: NODE subsec3.3#choose-n
REASON: F_n, mean ergodic theorem, choice of n'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec33-step1b
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1012-L1034
DISPOSITION: NODE subsec3.3#select-points
REASON: G_N, reverse Fatou, t0,t1,m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-lem-ratio
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lem-ratio@L1035-L1041
DISPOSITION: NODE subsec3.3#lem-ratio
REASON: eq:lem-ratio
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec33-conj
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1043-L1052
DISPOSITION: NODE subsec3.3#conjugate-identity
REASON: conjugate identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-ch5
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch5_forward_g@L1055-L1095
DISPOSITION: NODE subsec3.3#orbit-identities
REASON: eq:ch5_forward_g, eq:ch5_backward_g, thm2final, K
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec33-boundary
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L1097-L1133
DISPOSITION: NODE subsec3.3#boundary-estimate, subsec3.3
REASON: boundary-factor estimate, c_*, final contradiction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-corB-discussion-scope
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1137-L1149
DISPOSITION: EXCLUDED
REASON: scope remarks and noncollinear reduction (affine symplectic equivalence); not consumed by the proof of Cor B. The bridge L1150-L1161 is B-corB-discussion-bridge; the tail L1162-L1167 is B-corB-discussion-tail.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-corB-discussion-bridge
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1150-L1161
DISPOSITION: NODE sec4#shear
REASON: Translation invariance and metaplectic equivalence G(g,Lambda) <=> G(U_A g,Lambda~) with citation Groc2001 Section 9.4 (L1157); invoked at L1580-L1581. Proposed by slice-review-B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1

ITEM: B-corB-discussion-tail
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1162-L1167
DISPOSITION: EXCLUDED
REASON: U_A g need not be real-valued; scope remark on what Corollary B does not settle.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1

ITEM: B-sec3-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3@L842-L846
DISPOSITION: EXCLUDED
REASON: Section heading, label and one-sentence framing ("we focus on the proof ... (3,2) configurations"); no mathematical content beyond thm:32 (L847-L849). Proposed by slice-review-B (replaces deleted A.sec2.heading3).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1

ITEM: B-vanish-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:degen@L1365-L1366
DISPOSITION: EXCLUDED
REASON: Heading plus remark that Sec6 allows zero coefficients (duplicates rem:notuniform and the Sec6 hypothesis P_n not identically 0). Proposed by slice-review-B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-B
REVIEWER: global-review-1

ITEM: B-corB-discussion-restriction
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1168-L1189
DISPOSITION: NODE review:real#coefficient-normalization, review:real#conjugate-eliminate
REASON: restriction principle discussion, cites Cor 4 and three-point independence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-okoudjou-cor4
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1168-L1171
DISPOSITION: NODE review:real#coefficient-normalization
REASON: ext:okoudjou2019.cor4 edge removed by global-review-1 (G-4); the citation is only the name of the argument proved at L1194-L1200; coefficient normalization now depends on sec5#three-points-independent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-corB-stmt
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real@L289-L296
DISPOSITION: NODE review:real
REASON: statement (owned by slice C context; node owned here)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-corB-proof
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201
DISPOSITION: NODE review:real, review:real#conjugate-eliminate
REASON: proof of Corollary B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec4-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4-intro@L1209-L1217
DISPOSITION: EXCLUDED
REASON: expository overview; content realized by Sec6 and the case proofs; also contains the out-of-scope remark that incommensurably spaced collinear points need not admit this representation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-lambdan
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:lambdan@L1218-L1225
DISPOSITION: NODE eq:lambdan
REASON: Lambda_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec4-normalization
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#normalization@L1227-L1239
DISPOSITION: NODE sec4#normalization
REASON: reflection, relabeling, dilation D_a, Lambda^_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-ch6-relation
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_relation@L1240-L1250
DISPOSITION: NODE eq:ch6_relation
REASON: dependence relation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec6-stmt
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1253-L1271
DISPOSITION: NODE Sec6
REASON: Lemma 4.1 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec6-proof-factor
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1273-L1297
DISPOSITION: NODE Sec6#factor
REASON: d=0 case, factorization, eq:factored
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-factored
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:factored@L1292-L1297
DISPOSITION: NODE Sec6#factor
REASON: eq:factored
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec6-proof-circle
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1298-L1323
DISPOSITION: NODE Sec6#circle-roots
REASON: J1 roots, delta, bad sets
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec6-proof-offcircle
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1324-L1340
DISPOSITION: NODE Sec6#offcircle-roots
REASON: J2 roots; reuses eq:offcircle-ratio-2 from slice A
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-offcircle-ref
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1328-L1340
DISPOSITION: NODE Sec6#offcircle-roots
REASON: reference to eq:offcircle-ratio-2 (owned by slice A inside Sec3 proof); Sec6#offcircle-roots depends on eq:offcircle-ratio-2, not on Sec3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-sec6-proof-assemble
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Sec6@L1341-L1357
DISPOSITION: NODE Sec6#assemble
REASON: definition of P_n(N), measure bound, product
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-rem-notuniform
KIND: claim
SOURCE: source/arxiv-2607.26878v2-Revision.tex#rem:notuniform@L1359-L1363
DISPOSITION: NODE rem:notuniform
REASON: remark
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-vanish-stmt
KIND: lemma
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1367-L1374
DISPOSITION: NODE lem:vanish
REASON: Lemma statement; heading Section 4.2 text
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-vanish-proof1
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1377-L1382
DISPOSITION: NODE lem:vanish#nonzero-PQ
REASON: P_n,Q not identically zero
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-vanish-proof2
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1383-L1391
DISPOSITION: NODE lem:vanish#one-coefficient
REASON: lattice and Linnell
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-linnell-vanish
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#lem:vanish@L1386-L1390
DISPOSITION: NODE lem:vanish#one-coefficient
REASON: ext:linnell1999 edge
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1409
DISPOSITION: NODE sec4#good-set, sec4#proof-thmA
REASON: contradiction setup, S construction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case1
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1411-L1420
DISPOSITION: NODE sec4#case1
REASON: case (1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case2
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case2@L1422-L1449
DISPOSITION: NODE sec4#case2, sec4#case2#select, sec4#case2#lower-bound
REASON: case (2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case3
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case3@L1451-L1473
DISPOSITION: NODE sec4#case3, sec4#case3#points, sec4#case3#boundary-estimate
REASON: case (3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-Qratio
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:Qratio@L1486-L1493
DISPOSITION: NODE sec4#case4#R-ratio
REASON: eq:Qratio
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case4-setup
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1474-L1503
DISPOSITION: NODE sec4#case4#R-ratio, sec4#case4#select
REASON: R, Sec6 application, selection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-eq-ch6-backward
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq:ch6_backward@L1505-L1531
DISPOSITION: NODE sec4#case4#orbit
REASON: eq:ch6_backward and product
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case4-cancel
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1532-L1558
DISPOSITION: NODE sec4#case4#P-cancel, sec4#case4#Q-lower
REASON: D_r(t0) and Q-quotient bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-case4-final
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case4@L1559-L1564
DISPOSITION: NODE sec4#case4
REASON: final contradiction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-exhaust
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case-split@L1565-L1567
DISPOSITION: NODE sec4#case-split, sec4#proof-thmA
REASON: four cases exhaust a,b>0; Lambda_n independent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-subsystem
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#subsystem@L1567-L1573
DISPOSITION: NODE sec4#subsystem
REASON: finite F subsystem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-shear
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#shear@L1573-L1581
DISPOSITION: NODE sec4#shear
REASON: shear and metaplectic covariance
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-groc
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:real-discussion@L1157-L1157
DISPOSITION: NODE sec4#shear
REASON: ext:groc2001.metaplectic edge (citation printed at L1157 within the discussion region L1150-L1161; invoked at L1580-L1581 as the metaplectic bridge consumed by sec4#shear)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-thmA-stmt
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review:two-lines@L235-L243
DISPOSITION: NODE review:two-lines
REASON: Theorem A statement (context owned by slice C; node owned here)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: B-cite-linnell-thmA
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#case1@L1418-L1420
DISPOSITION: NODE sec4#case1
REASON: Linnell edge from case (1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-B
REVIEWER: slice-review-B

ITEM: C.def-TaMb
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-defs@L175-L177
DISPOSITION: NODE sec1#tfshift
REASON: definition of T_a, M_b
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.def-gabor-system
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-gabor@L178-L181
DISPOSITION: NODE sec1#tfshift
REASON: Gabor system is the set of tfShift images; independence convention is carried by each frozen statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.hist-conjecture
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-history@L183-L193
DISPOSITION: EXCLUDED
REASON: historical background on HRT conjecture and counterexamples; not in the closure of any frozen root; cited works faulhuber2026, oussa2026fourpoint, dai2026minimum, jasper2026 are not consumed by any proof; L190-L191 ("systems with at most three distinct shifts are linearly independent") is the same claim as sec5#three-points-independent, whose Section 5 use sites are modeled
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-heil1996-conj
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-history@L183-L184
DISPOSITION: EXCLUDED
REASON: conjecture attribution only; the consumed result (collinear independence) is the node ext:heil1996 via the section-5 use sites
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.oussa-program
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-oussa@L195-L210
DISPOSITION: EXCLUDED
REASON: survey of Oussa program and open cases; no proof consumes it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.classical-positive
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-classical@L213-L224
DISPOSITION: EXCLUDED
REASON: classical positive results survey; the results actually used are modeled at their use sites (ext:heil1996, ext:linnell1999, ext:demeter2012 at L1598,L1667-L1668); liu2019, Groc2001, heil2006, heil2015 not consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.overview
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-overview@L226-L232
DISPOSITION: EXCLUDED
REASON: prose overview of the three results
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.thmA-statement
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-two-lines@L235-L243
DISPOSITION: NODE review:two-lines
REASON: Theorem A statement; node owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.commensurable-remark
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-commens@L246-L252
DISPOSITION: EXCLUDED
REASON: reduction remark (translations and metaplectic changes of coordinates) justifying that Theorem A covers all parallel pairs; Theorem A is stated in normalized form and no frozen root consumes the reduction; cf. ext:groc2001.metaplectic (cross-slice)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.symmetric-family
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-symm@L254-L268
DISPOSITION: EXCLUDED
REASON: symmetric family Lambda_n and shear S_z: normalization remark, not consumed by a frozen root; comparison with okoudjou2019 Theorem 6 is commentary (ext:okoudjou2019.thm6 cross-slice); the shear S_z and symmetric reduction are re-derived and consumed at P L1573-L1581, modeled as sec4#shear (slice B); the Introduction copy is duplicate commentary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.proof-idea-thmA
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-idea-A@L270-L284
DISPOSITION: EXCLUDED
REASON: informal proof sketch of Theorem A; the actual proof is in other slices (sec4, sec2) and nodes there
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.restriction-principle
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-restr@L286-L288
DISPOSITION: EXCLUDED
REASON: pointer to okoudjou2019extension restriction principle; used in the proof of Corollary B (slice B)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.corB-statement
KIND: corollary
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-real@L289-L296
DISPOSITION: NODE review:real
REASON: Corollary B statement; node owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.corB-sketch
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-corB-sketch@L298-L305
DISPOSITION: EXCLUDED
REASON: informal sketch; the proof of Corollary B is at L1150-L1202 (review:real, slice B); the remark that metaplectic normalization need not preserve real-valuedness is commentary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cex-def-display
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-def@L307-L313
DISPOSITION: NODE sec1#counterexample-configs
REASON: definition of Lambda_{alpha,beta} display is the configuration in the frozen statement; citations oussa2026fourpoint, dai2026minimum are background only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cex-image-display
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-image@L314-L319
DISPOSITION: NODE sec1#counterexample-configs#image, sec1#counterexample-configs
REASON: computed image under translation and dilation D
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cex-argument
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cex-arg@L320-L325
DISPOSITION: NODE sec1#counterexample-configs#translation, sec1#counterexample-configs#dilation-covariance, sec1#counterexample-configs#dilation-real, sec1#counterexample-configs
REASON: translation invariance, dilation real-valuedness, application of Corollary B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.setup-E
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-setup-E@L327-L336
DISPOSITION: NODE def:E, sec1#tfshift, sec5#three-points-independent
REASON: setup for Theorem C: V, E, pi, dimension of V; intro citation of extension principle okoudjou2019extension is context
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.thmC-statement
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#review-extensions@L338-L345
DISPOSITION: NODE review:extensions.compact, review:extensions.null, review:extensions.dimH, review:extensions.totally-disconnected, review:extensions.ae-independent
REASON: Theorem C split into five independent anchors (ruling S-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.thmC-sketch
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-idea-C@L347-L354
DISPOSITION: EXCLUDED
REASON: informal sketch duplicating the Section 5 proof, which is fully modeled by nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.outline
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-outline@L356-L361
DISPOSITION: EXCLUDED
REASON: paper outline
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.sec5-intro
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec5-intro@L1590-L1602
DISPOSITION: NODE sec5#three-points-independent, sec1#tfshift
REASON: setup, pi notation, three-point independence giving dim V=3; citations heil1996, linnell1999 are cross-slice ext nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.def-E
KIND: definition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#def-E@L1604-L1613
DISPOSITION: NODE def:E, def:E#fourth-points
REASON: definition and its characterization of fourth points
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.level-set-remark
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#E-remark@L1615-L1618
DISPOSITION: EXCLUDED
REASON: remark relating E to extension function and counterexamples; commentary not consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.prop-Ebasic
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic@L1620-L1633
DISPOSITION: NODE prop:Ebasic.i, prop:Ebasic.ii
REASON: statement of Prop 5.2 (i),(ii). Part (iii) L1627-L1631 is covered by C.Ebasic-iii-statement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.Ebasic-iii-statement
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-iii@L1627-L1631
DISPOSITION: EXCLUDED
REASON: translation covariance E(g,Lambda_3+nu)=E(g,Lambda_3)+nu and span identity span G(g,Lambda_3+nu)=pi(nu)V (L1627-L1631, tail L1644-L1648) are not consumed by any in-scope proof (Theorems A, 3.1, B, C, counterexample corollary); the cocycle sentence L1642-L1643 is modeled separately as prop:Ebasic.iii#cocycle. Proposed by slice-review-C.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-1

ITEM: C.Ebasic-proof-i
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-i@L1636-L1638
DISPOSITION: NODE prop:Ebasic.i#closed, prop:Ebasic.i#bounded, sec5#tfshift-continuous, ext:okoudjou2019.cor2
REASON: closedness via continuity; boundedness by cited Corollary 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.Ebasic-proof-ii
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-ii@L1639-L1640
DISPOSITION: NODE prop:Ebasic.ii
REASON: vectors lie in three-dimensional V
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.Ebasic-proof-iii
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-proof-iii@L1642-L1648
DISPOSITION: NODE prop:Ebasic.iii#cocycle
REASON: only the cocycle sentence L1642-L1643 is modeled (prop:Ebasic.iii#cocycle); the span identity span G(g,Lambda_3+nu)=pi(nu)V and set identity at L1644-L1648 are EXCLUDED (see C.Ebasic-iii-statement): consumed by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.remark-after-Ebasic
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-remark@L1651-L1654
DISPOSITION: EXCLUDED
REASON: transition sentence to Proposition 5.3; content is modeled in prop:Econstraints.C1 and prop:Econstraints.C2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.prop-Econstraints
KIND: proposition
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints@L1656-L1663
DISPOSITION: NODE prop:Econstraints.C1, prop:Econstraints.C2
REASON: statement of Proposition 5.4 (constraints C1, C2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.Econstraints-proof
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1665-L1671
DISPOSITION: NODE prop:Econstraints.C1, prop:Econstraints.C2, ext:heil1996, ext:demeter2012
REASON: collinear and (2,2) independence contradict Ebasic(ii)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.thmC-commented
KIND: theorem
SOURCE: source/arxiv-2607.26878v2-Revision.tex#thmC-commented@L1677-L1685
DISPOSITION: EXCLUDED
REASON: TeX-commented-out theorem Estructure; not part of the compiled paper
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.proof-null
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-null@L1693-L1701
DISPOSITION: NODE review:extensions.null#fibre-bound, review:extensions.null#tonelli, review:extensions.null
REASON: measure zero via C1 and Tonelli
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.proof-dimH
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH@L1703-L1719
DISPOSITION: NODE review:extensions.dimH#choose-t, review:extensions.dimH#besicovitch, review:extensions.dimH#marstrand, review:extensions.dimH#contradiction, review:extensions.dimH, ext:besicovitch1952, ext:marstrand1954
REASON: Hausdorff dimension argument; Besicovitch (L1708) and Marstrand (L1713) citations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-besicovitch
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH-bes@L1708-L1709
DISPOSITION: NODE ext:besicovitch1952
REASON: cited external theorem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-marstrand
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-dimH-mar@L1713-L1714
DISPOSITION: NODE ext:marstrand1954
REASON: cited external theorem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.proof-td
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-td@L1721-L1762
DISPOSITION: NODE review:extensions.totally-disconnected#compact-connected, review:extensions.totally-disconnected#projection, review:extensions.totally-disconnected#graph, review:extensions.totally-disconnected#chord-ivt, review:extensions.totally-disconnected#parallel-chords, review:extensions.totally-disconnected
REASON: total disconnectedness argument: closure, projection, homeomorphism onto graph, chord IVT, parallel-line contradiction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.proof-ae
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-ae@L1764-L1788
DISPOSITION: NODE review:extensions.ae-independent#gram-closed, review:extensions.ae-independent#repeated-null, review:extensions.ae-independent#fibre-identity, review:extensions.ae-independent#tonelli, review:extensions.ae-independent
REASON: a.e. independence via Gram determinant set and Tonelli
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.display-G-D
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae-GD@L1765-L1771
DISPOSITION: NODE review:extensions.ae-independent#gram-closed
REASON: definition of G_g and D_g
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.eq-TonelliD
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#eq-TonelliD@L1784-L1787
DISPOSITION: NODE review:extensions.ae-independent#tonelli
REASON: displayed Tonelli identity eq:TonelliD
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.fig-chords
KIND: display
SOURCE: source/arxiv-2607.26878v2-Revision.tex#fig-chords@L1791-L1831
DISPOSITION: NODE review:extensions.totally-disconnected#parallel-chords
REASON: figure illustrating the chord contradiction; also tikz code lines
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-okoudjou-cor2
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-okoudjou-cor2@L1637-L1638
DISPOSITION: NODE ext:okoudjou2019.cor2
REASON: Corollary 2 of okoudjou2019extension used for boundedness
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-heil-linnell-3pt
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-3pt@L1597-L1598
DISPOSITION: NODE ext:heil1996, ext:linnell1999
REASON: three-point HRT
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-heil-collinear
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-collinear@L1666-L1667
DISPOSITION: NODE ext:heil1996
REASON: collinear independence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-demeter2012
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-dz@L1667-L1668
DISPOSITION: NODE ext:demeter2012
REASON: (2,2) independence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-okoudjou-principle
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-ext-principle@L1592-L1592
DISPOSITION: EXCLUDED
REASON: extension principle attribution, context
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.cite-oussa-dai-sec5
KIND: citation
SOURCE: source/arxiv-2607.26878v2-Revision.tex#cite-cex-sec5@L1617-L1618
DISPOSITION: EXCLUDED
REASON: counterexample citations in remark; background only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.sec5-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec5-heading@L1590-L1590
DISPOSITION: EXCLUDED
REASON: section heading (Section 5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: C.intro-heading
KIND: heading
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-heading@L174-L174
DISPOSITION: EXCLUDED
REASON: section heading (Introduction)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-C
REVIEWER: slice-review-C

ITEM: cov:dz-notation
KIND: heading
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-notation@L72-L72
DISPOSITION: EXCLUDED
REASON: notation [x],{x},dist-to-integer in intro; consumed inline (distInt frozen def)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-conj1.1
KIND: claim
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conj1.1@L55-L70
DISPOSITION: EXCLUDED
REASON: Conjecture 1.1, outside Prop 2.1 closure (S-1 scope)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-def1.2
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-def1.2@L73-L75
DISPOSITION: EXCLUDED
REASON: Definition 1.2 of (2,2) configuration, not used by Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-thm1.3
KIND: theorem
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.3@L76-L100
DISPOSITION: EXCLUDED
REASON: Theorem 1.3 (earlier result of [2]), not used by Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-thm1.4
KIND: theorem
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.4@L113-L123
DISPOSITION: EXCLUDED
REASON: Theorem 1.4 main theorem; out of scope (S-1); Prop 2.1 does not use it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-conv-asymp
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conv-asymp@L124-L130
DISPOSITION: NODE dz:prop2.1
REASON: notation A<~B, ~_p, e(x), |A|; this region (L124-L130) is the only place defining the implicit-constant rule (depend on the fundamental parameters of Thm 1.4); read as alpha, E, D, delta (author-approved interpretation) and recorded in CONSTANT_SCOPE/NOTE of dz:prop2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-setup
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-setup@L131-L146
DISPOSITION: NODE dz:eq1
REASON: display (1), with irrationality and kth convergent setup
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq2
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq2@L147-L150
DISPOSITION: NODE dz:eq2
REASON: display (2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-ref7
KIND: citation
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ref7@L151-L151
DISPOSITION: NODE ext:niven1966
REASON: citation [7] (Niven-Zuckerman) for continued-fraction facts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq3
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq3@L152-L160
DISPOSITION: NODE dz:eq3
REASON: existence claim of E, D and display (3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-Mk
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-Mk@L161-L162
DISPOSITION: NODE dz:Mk
REASON: definition of M_k and 'M_k>=1'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-prop2.1
KIND: proposition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-prop2.1@L167-L195
DISPOSITION: NODE dz:prop2.1
REASON: Proposition 2.1 with displays (4), (5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-rem2.2
KIND: claim
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rem2.2@L196-L196
DISPOSITION: NODE dz:prop2.1
REASON: Remark 2.2: N-independence of constants, recorded in CONSTANT_SCOPE of the root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-p-start
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-p-start@L197-L230
DISPOSITION: NODE dz:prop2.1#coprime-perm, dz:prop2.1#roots-of-unity, dz:prop2.1#root-product-size
REASON: benchmark product identity and ~_delta 1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq6
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq6@L231-L244
DISPOSITION: NODE dz:prop2.1#ineq6
REASON: display (6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-n_i
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-n_i@L245-L258
DISPOSITION: NODE dz:prop2.1#window, dz:prop2.1#small-N
REASON: choice of n_1..n_200; regime 100<N<200 ignored in print, see dz:prop2.1#small-N
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq7
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq7@L259-L267
DISPOSITION: NODE dz:prop2.1#est7
REASON: display (7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-ratio
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ratio@L268-L316
DISPOSITION: NODE dz:prop2.1#ratio-identity
REASON: ratio identity and <1/2 bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-harm
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-harm@L317-L355
DISPOSITION: NODE dz:prop2.1#harmonic-sum
REASON: sum log(1/delta) bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq8
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq8@L317-L356
DISPOSITION: NODE dz:prop2.1#est8
REASON: display (8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-setA
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-setA@L357-L375
DISPOSITION: NODE dz:prop2.1#A-small
REASON: definition of A
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq9
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq9@L376-L376
DISPOSITION: NODE dz:prop2.1#eq9
REASON: display (9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-A-1/10
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-A-1/10@L377-L395
DISPOSITION: NODE dz:prop2.1#A-small
REASON: abs(z_n)<1/10 estimate
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-easy
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-easy@L396-L412
DISPOSITION: NODE dz:prop2.1#log-elem
REASON: 'It is easy to check' inequality for abs((1+z)/e^z)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-zn
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-zn@L413-L428
DISPOSITION: NODE dz:prop2.1#zn-bound
REASON: bound for abs(z_n)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-zn2
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-zn2@L429-L438
DISPOSITION: NODE dz:prop2.1#zn-square-sum
REASON: sum abs(z_n)^2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-prodexp
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-prodexp@L439-L468
DISPOSITION: NODE dz:prop2.1#A-product-exp
REASON: product ~ abs(exp(sum))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-t
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-t@L469-L483
DISPOSITION: NODE dz:prop2.1#t-and-eq10
REASON: t, M abs(t)=1 and display (10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-taylor
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-taylor@L484-L510
DISPOSITION: NODE dz:prop2.1#taylor
REASON: Taylor step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-rewrite
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rewrite@L511-L549
DISPOSITION: NODE dz:prop2.1#reindex
REASON: rewrite with n*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq11
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq11@L550-L550
DISPOSITION: NODE dz:prop2.1#eq11
REASON: display (11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-pinv
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-pinv@L551-L551
DISPOSITION: NODE dz:prop2.1#pinv
REASON: p^-1=N_{k-1} for odd k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-ai
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ai@L552-L558
DISPOSITION: NODE dz:prop2.1#ai-bound
REASON: a_i<=DM from (3) and CF recurrences (recurrences cited to [7], second use site "See [7]" at L553 is a use of ext:niven1966); i=1 case lies outside the j>=1 reading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-rho
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rho@L559-L565
DISPOSITION: NODE dz:prop2.1#cf-ratio
REASON: rho_i recurrence and reversed continued fraction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq12
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq12@L566-L569
DISPOSITION: NODE dz:prop2.1#eq12
REASON: display (12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-l0
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-l0@L570-L574
DISPOSITION: NODE dz:prop2.1#choose-l0, dz:prop2.1#A-empty
REASON: choice of l0; L570-L574 are silent on N delta<=100 and on the empty base case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-far
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-far@L574-L606
DISPOSITION: NODE dz:prop2.1#far-part
REASON: far part of the sum
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-near
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-near@L607-L617
DISPOSITION: NODE dz:prop2.1#near-rewrite
REASON: near part rewriting
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-trivial
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-trivial@L618-L624
DISPOSITION: NODE dz:prop2.1#small-j-bound, dz:prop2.1#choose-l1
REASON: trivial case and choice of l1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-conv
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conv@L625-L644
DISPOSITION: NODE dz:prop2.1#convergent-approx
REASON: approximation by c_l/M_l
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-shift
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-shift@L632-L661
DISPOSITION: NODE dz:prop2.1#shift-bound
REASON: shift bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-Cl
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-Cl@L662-L708
DISPOSITION: NODE dz:prop2.1#Cl-def, dz:prop2.1#Cl-count, dz:prop2.1#frac-stability
REASON: definition of C_l, count and stability of fractional parts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-errblock
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-errblock@L709-L778
DISPOSITION: NODE dz:prop2.1#error-block
REASON: block error
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-eq13
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq13@L779-L787
DISPOSITION: NODE dz:prop2.1#eq13
REASON: display (13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-errsum
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-errsum@L779-L787
DISPOSITION: NODE dz:prop2.1#error-sum
REASON: sum of error terms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-mainblock
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-mainblock@L788-L835
DISPOSITION: NODE dz:prop2.1#residue-harmonic, dz:prop2.1#main-block
REASON: residue-class sum and O(M_l^-1/2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-mainsum
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-mainsum@L836-L856
DISPOSITION: NODE dz:prop2.1#main-sum, dz:prop2.1#eq11
REASON: summing over l and conclusion (11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-final
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-final@L197-L856
DISPOSITION: NODE dz:prop2.1#exp-sum-bounded, dz:prop2.1#assembly
REASON: global assembly (never explicitly written by DZ)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-cor2.3
KIND: corollary
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-cor2.3@L858-L1110
DISPOSITION: EXCLUDED
REASON: Corollary 2.3 and later proof of Theorem 1.4: out of scope (ruling S-1); no Prop 2.1 step uses them
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-thm1.4-proof
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.4-proof@L881-L1017
DISPOSITION: EXCLUDED
REASON: proof of Theorem 1.4: out of scope (S-1); not used by Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cov:dz-refs
KIND: citation
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-refs@L1111-L1120
DISPOSITION: EXCLUDED
REASON: bibliography; only [7] consumed (ext:niven1966)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-D
REVIEWER: slice-review-D

ITEM: cite:okoudjou2019.thm6
KIND: citation
SOURCE: external:okoudjou2019extension#Theorem-6
DISPOSITION: NODE ext:okoudjou2019.thm6
REASON: cited at L855-L858 and L267-L269 for the (3,2) regimes not treated in Section 3 (P L855-L859; statement unpinned, node DISPUTED; item left unreviewed pending the route ruling)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: -

ITEM: cite:okoudjou2019.cor4
KIND: citation
SOURCE: external:okoudjou2019extension#Corollary-4
DISPOSITION: EXCLUDED
REASON: not consumed: P proves Corollary B in full at L1194-L1200 (the printed "restriction principle" at L287 and L1171-L1172 only names the argument from three-point independence; node ext:okoudjou2019.cor4 deleted)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: cite:demeter2010
KIND: citation
SOURCE: external:demeter2010linear#conjugate-trick
DISPOSITION: EXCLUDED
REASON: attribution of the name "conjugate trick" (demeter2010linear, P L987-L990); the identity is proved at L1043-L1052, so ext:demeter2010 was deleted
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: cite:groc2001.metaplectic
KIND: citation
SOURCE: external:Groc2001#Section-9.4
DISPOSITION: NODE ext:groc2001.metaplectic
REASON: metaplectic covariance cited at L1157 (discussion region L1150-L1161) and used for the shear at L1573-L1586 (P L1580-L1581)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: cite:mean-ergodic
KIND: citation
SOURCE: external:standard#mean-ergodic-theorem
DISPOSITION: NODE ext:mean-ergodic
REASON: mean ergodic theorem for rotation by 1/v used at L996-L1003 (not in the bibliography)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: G-route-thm32-sec3
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec3-proof@L851-L1133
DISPOSITION: NODE thm:32#route-sec3
REASON: route 1 for Theorem 3.1 (Section 3 case analysis plus the a-rational regime attributed to the cited paper); added by global-review-1 (G-2) per orchestrator ruling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: G-route-thm32-thmA
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#intro-thmA-remark@L265-L268
DISPOSITION: NODE thm:32#route-thmA
REASON: printed remark that Theorem A at n=1 completes the symmetric (3,2) case; route 2 for Theorem 3.1, added by global-review-1 (G-2) per orchestrator ruling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAr
REVIEWER: global-review-1

ITEM: route:R-2:review:two-lines
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-2
DISPOSITION: NODE review:two-lines#r2
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-3:prop:Ebasic.i#bounded
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-3
DISPOSITION: NODE prop:Ebasic.i#bounded#r3
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-4:prop:Econstraints.C1
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-4
DISPOSITION: NODE prop:Econstraints.C1#r4
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-4:prop:Econstraints.C2
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-4
DISPOSITION: NODE prop:Econstraints.C2#r4
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-5:review:extensions.ae-independent
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-5
DISPOSITION: NODE review:extensions.ae-independent#r5
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-6:review:real
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-6
DISPOSITION: NODE review:real#r6
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:R-7:subsec3.3#choose-n
KIND: citation
SOURCE: external:HRTSym-DEVIATIONS#R-7
DISPOSITION: NODE subsec3.3#choose-n#r7
REASON: approved project proof route, outside the source corpus
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:review:two-lines
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#sec4#proof-thmA@L1393-L1586
DISPOSITION: NODE review:two-lines#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:prop:Ebasic.i#bounded
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Ebasic-i-bounded@L1637-L1638
DISPOSITION: NODE prop:Ebasic.i#bounded#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:prop:Econstraints.C1
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
DISPOSITION: NODE prop:Econstraints.C1#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:prop:Econstraints.C2
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#Econstraints-proof@L1666-L1670
DISPOSITION: NODE prop:Econstraints.C2#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:review:extensions.ae-independent
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#ae@L1764-L1788
DISPOSITION: NODE review:extensions.ae-independent#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:review:real
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#proof-corB@L1193-L1201
DISPOSITION: NODE review:real#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6

ITEM: route:printed:subsec3.3#choose-n
KIND: proof-region
SOURCE: source/arxiv-2607.26878v2-Revision.tex#subsec:3.3@L992-L1010
DISPOSITION: NODE subsec3.3#choose-n#printed
REASON: printed source proof, modeled as an alternative route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: graph-writer-5
REVIEWER: graph-review-6
