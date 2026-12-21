# Slice topology review — reviewer tag slice-review-A — slice-A (paper Section 2, P L368-L840)
Re-read: P L368-L840 in full; DZ text/frozen statement HRTSym/Frozen/DZProp21.lean; manifest entry DZProp21_v1 (FROZEN_FILE/DECL/ANCHOR_ID/ABI of node dz:prop2.1 all match manifest). Not edited: any repository file.

## 1. Node verdicts
sec2#normalization | ACCEPT (L373-397 re-read; identity D_a M_β T_α = M_{aβ}T_{α/a}D_a and Λ=diag(a^-1,a)Λ0 checked directly)
sec2#relation-derive | ACCEPT (SOURCE_GAP correctly flagged: L400-408 "The following relation holds" with no derivation)
sec2#relation-coeffs-nonzero | CHANGE: SOURCE_HYPOTHESES must not contain the cited results; replace by "relation of sec2#relation-derive holds for the nontrivial dependence (contradiction hypothesis); Lambda normalized". The known (2,2)/(1,3) independence is a proof ingredient and is already carried by the ext:* DEPS (Phase 4: never launder proof content into a statement). Also extend NOTE SOURCE_GAP: the vanishing cases are not all "equally spaced collinear": c1=0 or c2=0/c3=0 leaves a general (2,2) set (DZ Thm 1.4 is for all (2,2), fine), d1=0 or d2=0 leaves 3 equally spaced collinear points + 1 off-line point, a (3,1) set, which is not obviously Heil/Linnell; several coefficients vanishing at once is also unaddressed.
sec2#relation | ACCEPT
sec2#omega | ACCEPT
sec2#decay-pointwise | ACCEPT
eq:L2decay | ACCEPT
sec2#good-set | CHANGE: SOURCE_HYPOTHESES names "sec2#omega, eq:L2decay constructions" (proof ingredients); replace by "g nonzero in L2; relation and its nonzero coefficients hold (Omega, A, S as constructed in the section)". Edge locator for eq:L2decay cites L443-L452 (the prerequisite's own site); use site is L454-L462 -> change that EDGE locator to #sec2-good-set@L454-L462.
sec2#cf-setup | CHANGE: (i) add a DEP on the new node prop2.1#reduce-mod-one (below), because dz:eq1/eq2/eq3 are stated for 0<alpha<1 and P uses them for any irrational a>0 (L468-L486: "Fix an irrational alpha", no reduction mod 1); (ii) SOURCE_HYPOTHESES "alpha irrational" should read "alpha irrational (used with alpha=a>0 of Sec. 3)"; NOTE should carry SOURCE_GAP: for the reduction.
rem:parity#beta-cf | ACCEPT (CF expansions of 1-theta re-derived: a1>=2 -> [0;1,a1-1,a2,..], a1=1 -> [0;a2+1,a3,..]; denominators shift by one so parity flips). Optional: add DEP on prop2.1#reduce-mod-one for "alpha and theta have the same denominators".
rem:parity#index-shift | CHANGE: NOTE must start with "SOURCE_GAP:" - the claim "successive denominator ratios agree after the index shift ... condition defining E remains valid after increasing D" (L519-L528) is asserted without proof (check by hand: shift +1 adds the ratio 1/a1 to the min; shift -1 drops the j=1 ratio; both are fine, but it is an asserted bridge, not a one-line algebra step).
rem:parity#conjugation | CHANGE: DEPS rem:parity#beta-cf is not consumed (only the definition beta=1-{alpha}, restated in this node's hypotheses, is used; no CF expansion enters). Set DEPS: - and drop the EDGE. (Low severity.)
rem:parity#grid | CHANGE: same as conjugation - DEPS: - and drop EDGE (only beta=1-{alpha} and y={-x} are used; reflection n -> N-n on the grid, with n=N<->0 mod 1).
rem:parity | CHANGE: SOURCE_QUANTIFIERS wrong order: printed constants are "independent of N" (L545-546), so delta precedes the constants and k. Replace by "alpha, E, D, delta; exists constants c1,c2>0; for all even k in E with N=N_k>100; for all x in [0,1] satisfying the separation hypothesis". Also add DEP prop2.1#reduce-mod-one (frozen anchor requires alpha in (0,1); for the application to beta=1-{alpha} in (0,1) this is fine, but the conjugation identity starts from alpha itself).
prop2.1 | CHANGE: (i) STATEMENT_SOURCE range L501-L507 -> L501-L505 (\end{prop} is L505; L506-507 blank; manifest also cites 501-505). (ii) SOURCE_QUANTIFIERS order "alpha,(E,D), then k in E, delta, x" is wrong; the conclusion "~_delta 1" makes the constants depend on delta and not on k/N/x, so use "alpha, E, D, delta; exists c1,c2>0; for all k in E with N_k>100; for all x ..." (this is exactly the frozen dz_prop21 order). (iii) add DEP prop2.1#reduce-mod-one and NOTE "SOURCE_GAP: odd case needs alpha in (0,1); P applies it to arbitrary irrational alpha>0 with no reduction". The odd/even split (dz:prop2.1 for odd k, rem:parity for even k) is a legitimate AND (both cases needed to cover all k in E).
Sec3#factorization | ACCEPT
Sec3#circle-measure-Ca | ACCEPT (hypothesis a>0 is not discharged by any edge - see Sec3 below)
Sec3#circle-bad-sets | ACCEPT (6 delta: 2 delta + N*4 delta/N checked; 12 C_a delta checked)
Sec3#circle-reduce | ACCEPT
eq:circle-bounds | ACCEPT (conditional premise alpha in (0,1) of the frozen anchor is only discharged once prop2.1#reduce-mod-one exists; see below)
Sec3#offcircle-setup | CHANGE: SOURCE_CONCLUSION "L_j=||phi_j||_inf" must be "L_j=||phi_j'||_inf" (L689-L692 print the sup norm of the DERIVATIVE; phi_j itself is unbounded-in-sign log and not the Lipschitz constant).
eq:riemsum | ACCEPT
eq:riemansumcomponent | ACCEPT
Sec3#offcircle-sum-bound | ACCEPT
eq:offcircle-ratio-2 | ACCEPT
Sec3#combine-delta | CHANGE: add DEPS Sec3#factorization (J_1,J_2 are defined from the roots rho_j; L760-L766 "Let J_1={j:|rho_j|=1}" ), EDGE locator Sec3@L760-L766. (circle-bad-sets reaches it only transitively; the target's own proof consumes the roots.) Also NOTE: measurability of P(N) implicit - fine.
Sec3#combine-constants | ACCEPT
Sec3 | CHANGE: STATEMENT_SOURCE L572-L584 -> L572-L582; PROOF_SOURCE L586-L835 -> L587-L834. SOURCE_HYPOTHESES add "a>0 (normalization of sec2#normalization; used in C_a=ceil(a)/a)" and add DEPS sec2#normalization with EDGE locator Sec3#circle-measure-Ca use at L649-L662 ("C_a = ceil(a)/a" requires a>0; the lemma text itself prints only "a not in Q").
rem:sequence | ACCEPT

Consumed external/DZ nodes (not owned by slice-A, comments only):
ext:demeter2012 / ext:heil1996 / ext:linnell1999 | ACCEPT as leaves (SOURCE_HYPOTHESES "as in the cited result" is weak but consistent with EXTERNAL_POLICY; DZ Thm 1.4 text at DZ L113 matches).
dz:prop2.1 | ACCEPT (FROZEN_FILE/DECL/ANCHOR_ID/ABI_SHA256 equal manifest entry DZProp21_v1; Lean statement has hypotheses 0<alpha<1, E,D with j in 1..k, delta in (0,1/100), conclusion exists c1,c2 for all odd k in E, N_k>100, x in [0,1] - matches node fields).
dz:eq3 | ACCEPT (its NOTE asks slice A to list it; sec2#cf-setup does).

## 2. Coverage ITEM verdicts
A.s2.intro | ACCEPT
A.s2.config | ACCEPT
A.s2.reflect | ACCEPT
A.s2.dilation | ACCEPT
A.s2.dilation-id | ACCEPT
A.s2.Lambda | ACCEPT
eq:ch3_relation | ACCEPT
A.s2.cite-relation | ACCEPT
A.s2.omega | ACCEPT
A.s2.tonelli | ACCEPT
A.s2.egorov | ACCEPT
eq:L2decay | ACCEPT
A.s2.orbit | ACCEPT
A.s2.dz-motivation | ACCEPT (L463-L466; but see cite-dz)
A.s2.notation | ACCEPT
A.s2.cf-facts | ACCEPT
A.s2.EDchoice | ACCEPT
A.s2.N100 | ACCEPT
A.s2.Mk | ACCEPT
A.s2.conv-note | ACCEPT
A.s2.cite-dz | CHANGE: SOURCE range L466-L467 is blank/non-citation; the citation sentence "we now recall two results from their work" is at L463-L464 (\cite{demeter2012proof} at L464). Use #sec2@L463-L464; also overlaps A.s2.dz-motivation (L463-466), so either merge the two items or make cite-dz L464 only. The "two results" are Prop 2.1 and Cor 2.3 (the latter EXCLUDED) - REASON should say so.
prop2.1 | ACCEPT (item disposition; range fix goes with node: item SOURCE L501-L507 -> L501-L505)
A.prop21.cite | ACCEPT
rem:parity | ACCEPT
A.parity.cf | ACCEPT
A.parity.shift | ACCEPT
A.parity.conj | ACCEPT
A.parity.grid | ACCEPT
coro2.3 | ACCEPT (grep: ref{coro2.3} occurs only at L554 (label) and L565; not used after L840; exclusion is by author ruling)
A.cite-cor23 | ACCEPT
A.s2.transition | ACCEPT
Sec3 | ACCEPT (with node range fix L572-L582)
A.sec3.fact | ACCEPT
A.sec3.circle-def | ACCEPT
A.sec3.circle-badsets | ACCEPT
A.sec3.circle-measure | ACCEPT
A.sec3.circle-apply | ACCEPT
eq:circle-bounds | ACCEPT
A.sec3.off-setup | ACCEPT
eq:riemsum | ACCEPT
eq:riemansumcomponent | ACCEPT
A.sec3.off-sum | ACCEPT
eq:offcircle-ratio-2 | ACCEPT
A.sec3.delta | ACCEPT
A.sec3.consts | ACCEPT
A.sec3.cites | ACCEPT
rem:sequence | ACCEPT
A.sec2.heading3 | CHANGE: L842 lies outside slice-A's range (L368-L840) and is owned by slice B; remove from slice-A or set EXTRACTOR to slice-B (harmless otherwise).

## 3. Missing nodes (full schema blocks)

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: P never states this reduction for the odd case (it appears only implicitly in rem:parity, which sets theta={alpha} at L510). Needed because dz:prop2.1 (frozen) assumes 0<alpha<1 while Sec. 3 applies Prop 2.1 with alpha=a>0 arbitrary irrational (eq:circle-bounds, L666-L684). Consumers to add DEPS: sec2#cf-setup, prop2.1, rem:parity (and optionally rem:parity#beta-cf). EDGE locators: sec2#cf-setup -> #sec2-cf-setup@L468-L486; prop2.1 -> #prop2.1@L501-L507 (use of dz:prop2.1 for alpha>1); rem:parity -> #rem:parity@L510-L512.

## 4. Summary
Nodes reviewed: 29 slice-A nodes + 3 ext:* + dz:eq3 + dz:prop2.1 (comments). Verdicts on the 29: 17 ACCEPT, 12 CHANGE, 0 DISPUTE. Coverage ITEMs: 48 reviewed: 46 ACCEPT, 2 CHANGE (A.s2.cite-dz, A.sec2.heading3). One missing node proposed.
Cross-slice note (no edge owned here): Sec6 proof (P L1314, L1329) cites "Lemma Sec3 gives a bad set B_{delta,j,N}" and eq:offcircle-ratio-2; slice B should depend on Sec3#circle-bad-sets / eq:offcircle-ratio-2 (not only Sec3). eq:L2decay is used at L971, L1128, L1407, L1448, L1471, L1563 (slice B).
