# Topology review of slice-D (DZ Prop 2.1 proof), reviewer tag: slice-review-D
Source re-read: DZ txt L124-L200, L196-L856 (all of the proof), PDF pp.153-156 rendered (formulas checked visually), P L495-L510, frozen DZProp21.lean + manifest entry DZProp21_v1 (id, file, export HRTSym.dz_prop21, contract dz.prop21 v1, ABI 18072f5f... all match the graph root FROZEN_* fields).
Structural checks run: 46 slice-D nodes; every DEPS list equals its EDGE targets; no cycles; all slice-D nodes except dz:eq3 are in the closure of dz:prop2.1 (eq3 is consumed by sec2#cf-setup, correct); no cross-slice deps leave the slice.

## 1. Nodes

ext:niven1966 | CHANGE: SOURCE_CONCLUSION must also list the facts that consumers use but the node omits: (i) for EVERY finite/infinite regular CF the convergent numerators/denominators satisfy h_m=a_m h_{m-1}+h_{m-2} (used for the reversed CF <a_k..a_1> in eq12/eq13), (ii) gcd(h_m,q_m)=1 for every convergent (used in Cl-count for c_l,M_l; only gcd(p_k,N_k)=1 is listed now), (iii) index conventions a_0=0 (alpha in (0,1)), N_0=1, N_1=a_1, N_{-1}=0, and the "l-th convergent of p^-1/N is c_{l-1}/M_{l-1}" shift (L570). Reference [7] = Niven-Zuckerman 1966 confirmed at txt L1121.
dz:eq1 | ACCEPT
dz:eq2 | CHANGE: SOURCE_QUANTIFIERS "k>=1" is not printed (print has no range; k-1 index forces k>=1). Write "k in N (printed without range; indices k-1 need k>=1, implicit)".
dz:eq3 | ACCEPT (SOURCE_GAP real: L152-L160 "Since N_k<=N_{k+1}, there exist ..." has no argument; the dichotomy inf r_j>0 / inf r_j=0 with strict running minima is correct. Cross-slice: sec2#cf-setup lists it, good.)
dz:Mk | CHANGE: add DEPS ext:niven1966 (M_k>=1 needs N_k<=N_{k+1} in addition to (1); that monotonicity is not a consequence of dz:eq1). EDGE: ext:niven1966 | txt#def-Mk@L161-L162.
dz:prop2.1#coprime-perm | ACCEPT
dz:prop2.1#roots-of-unity | ACCEPT
dz:prop2.1#root-product-size | CHANGE: CONSTANT_SCOPE -> "c_delta depends only on delta" (the node's own conclusion says so; only the third clause of (4) is used; the alpha/D clause is boilerplate and widens the scope).
dz:prop2.1#ineq6 | CHANGE: add DEPS ext:niven1966 (N_{k+1}>=N_k, listed in the NOTE as needed but not an edge). Without it the step has a hidden external input.
dz:prop2.1#window | CHANGE: (a) SOURCE_CONCLUSION states more than is printed. Print (L245-L248) says only "let 1<=n_1,...,n_200<=N be such that ||x-n_i p/N||<=100/N": no distinctness, no "these are all such n". Record the printed claim and put distinctness + exhaustiveness (every n not among the n_i has ||x-np/N||>100/N, used at ratio-identity L300, A, harmonic-sum, zn-square-sum) in SOURCE_GAP. (b) GAP SCOPE CORRECTION: the failure regime is 100<N<200, NOT N<=200. For N>=200 the closed window {j: dist(j,Nx mod N)<=100} has exactly 200 integers because Nx is not an integer (third clause of (4) with delta>0), and for N=200 these are 200 distinct residues. For 101<=N<=199 the window exceeds a full period, only N<200 distinct indices exist, 200 distinct n_i do not. If repetitions were allowed the later product over n!=n_i would double count. So the gap is real but benign: for N<200 take all n as near indices, (7) holds with N factors (constants depend on delta), and A, "n!=n_i" groups are empty (see proposed node #small-N).
dz:prop2.1#est7 | CHANGE: SOURCE_CONCLUSION replaces the printed (7) "delta^3 <~ prod <~ delta^-1" (universal implicit constants, L259-L267) by a weaker "constants c<=C depending on delta". Record the printed claim; put the weaker form (the only one consumed by assembly) in NOTE. Gap description needs one correction: naive factor-by-factor bounds give c^200 delta^{+-200}, they do NOT show the printed exponents; to get delta^{3}, delta^{-1} one would also have to count that only O(1) of the 200 factors can be near the critical scale (alpha n_i = n_i p/N + O(1/N) and the n_i p/N are 1/N-separated). Since the exponents are unjustified as printed, SOURCE_GAP stays. CONSTANT_SCOPE -> "delta only".
dz:prop2.1#ratio-identity | ACCEPT (constant 10 and strict <1/2 verified: |1-e(s)|<=2pi/N, |e(y)-1|>=4||y||, ||y||>100/N gives <=pi/(2N||y||)<1/60<1/2.) Minor: CONSTANT_SCOPE should be "absolute".
dz:prop2.1#harmonic-sum | ACCEPT (CONSTANT_SCOPE "absolute"; log(1/delta) explicit.)
dz:prop2.1#est8 | CHANGE: CONSTANT_SCOPE -> "delta only" (per its own conclusion).
dz:prop2.1#eq9 | ACCEPT (needs 0<|z|; fine)
dz:prop2.1#A-small | CHANGE: CONSTANT_SCOPE -> "none" (no constants). SOURCE_GAP text correct: printed numerators (2n/N^2M)/(100/2N) are not what (9) gives (numerator <4 pi n/(N^2 M), denominator >=pi*100/N) but the result n/(25NM)... <1/10 holds; also (9) is applied to s=alpha n-np/N (|s|<=1/N<1/10) and to a real representative of y with |y|=||y||<delta<1/100.
dz:prop2.1#log-elem | ACCEPT
dz:prop2.1#zn-bound | CHANGE: CONSTANT_SCOPE -> "absolute" (4n/(M N^2 ||.||)<=4/(N||.||) uses only n<=N, M>=1). Stated scope (delta, D) contradicts A-product-exp "C absolute" which consumes it via zn-square-sum.
dz:prop2.1#zn-square-sum | CHANGE: CONSTANT_SCOPE -> "absolute" (shells i>=100, <=2 grid points per shell). Same reason.
dz:prop2.1#A-product-exp | CHANGE: add DEPS dz:prop2.1#ratio-identity (z_n and the identity ratio=|1+z_n| for n in A are defined there; A-small reaches it only transitively and A-product-exp's conclusion is stated in z_n).
dz:prop2.1#t-and-eq10 | ACCEPT (SOURCE_GAP real and correct: (10) needs x in [delta,1-delta] to exclude the wrap-around ||x-np/N||<delta with x-{np/N} near +-1.)
dz:prop2.1#taylor | ACCEPT (note re accumulated error verified: sum |s| <= |A|/(NM)<=1, sum s^2/|y| <= N*N^-2/(100/N) = 1/100, absolute.)
dz:prop2.1#reindex | CHANGE: add DEPS dz:prop2.1#t-and-eq10 (t is defined there and the statement is in t). NOTE: the "residue 0 versus N" worry does not arise: |x-m/N|<delta and x in [delta,1-delta] force 0<m<N; only the closed/strict mismatch at ||.||=delta (equality can occur) is real and costs <=2 terms. Also the closed-range "<=delta" in (11) vs strict "<delta" in A should be recorded.
dz:prop2.1#pinv | ACCEPT
dz:prop2.1#ai-bound | CHANGE: (a) add DEPS ext:niven1966 (a_i<=N_i/N_{i-1} uses N_i=a_iN_{i-1}+N_{i-2}, L555-L557 "See [7]"; no edge now). (b) NEW GAP: under the frozen reading j>=1 of (3), "a_i <~ DM for i<=k+1" follows only for i>=2 (j=i-1>=1; i=k+1 needs D>=1 which follows from j=k). For i=1, a_1<=D M is not derivable; one has a_1<=a_1 M with a_1=floor(1/alpha) depending on alpha, so CONSTANT_SCOPE must name alpha explicitly (not just via D). Add to NOTE as SOURCE_GAP: "i=1 under j>=1 reading". (c) The derivation in the NOTE is otherwise correct.
dz:prop2.1#cf-ratio | CHANGE: SOURCE_CONCLUSION add the consequences actually consumed downstream (eq12, eq13, Cl-count, convergent-approx): numerator recurrence M_{l+1}=a_{k-l}M_l+M_{l-1} (M_{-1}:=? convention), gcd(c_l,M_l)=1, and the fixed indexing convention. DZ's l (L566-L571) is unpinned: "convergents of N/p^-1 denoted M_l/c_l, (12) for each l<=k, last convergent equals p^-1/N, M_k=N" is only consistent with 1-based l (M_1=a_k, M_k=N=N_k); say so. Alternatively add ext:niven1966 DEPS to eq12, eq13, Cl-count.
dz:prop2.1#eq12 | CHANGE: add DEPS ext:niven1966 or fix via cf-ratio (see above): the edge text "M_{l+1}=a_{k-l}M_l+M_{l-1}" cites a recurrence that cf-ratio does not state. Record index convention (1-based l, range l<=k-1 for l+1<=k). CONSTANT depends on D (and alpha via a_1; see ai-bound).
dz:prop2.1#eq13 | CHANGE: same dependency issue (numerator recurrence with a>=1; ext:niven1966 or cf-ratio). Initial indices: M_{i-1}>=M_{i-2} needs M_0:=1 or l>=2 convention; state it.
dz:prop2.1#choose-l0 | CHANGE: (a) SOURCE_CONCLUSION adds the premise "if N delta>100" that is not printed; the printed claim (L571-L574) is unconditional: "Choose l0 such that N delta/M^{3/2} <~ M_{l0}^{3/2} < N delta". Record unconditional; case analysis goes into SOURCE_GAP / new node #A-empty. (b) GAP REFINEMENT: the NOTE blames N delta<1. Even with N delta>100 existence can fail: needs some convergent numerator M_l with M_l^{3/2}<N delta, but M_1=a_k can be as large as ~DM, and a_k^{3/2}>=N delta is possible (e.g. N=10^6, delta=10^-3, a_k=150). Then one must allow the empty base case (M_0:=1, empty near range); the lower bound N delta/M^{3/2}<~1 then holds because a_k<=DM gives M^{3/2}>=(a_k/D)^{3/2}>~N delta. (c) l0<=k-1 holds since M_k=N, N^{3/2}>=N delta. Gap is real.
dz:prop2.1#far-part | CHANGE: the printed display (L574-L576) bounds the sum by (1/M) sum 1/i, i.e. the proof bounds the sum of absolute values; the node's conclusion |sum| does not transfer to the sub-range |x-n/N|<=delta, >=100/N used in (11) (a bound on |sum| does not control a partial sum). State the conclusion as (1/M) sum |terms| <= C_delta over n with |x-n/N|>=M_{l0}^{3/2}/N (any range inside [0,1]).
dz:prop2.1#near-rewrite | ACCEPT (SOURCE_GAP real and well described.) Required addition to NOTE: u = N_{k-1} n_0/N mod 1 depends on x,N,k; every downstream estimate (Cl-count ... main-sum) must hold uniformly in u (see those nodes). The terms 0<|j|<100 added back cost (1/M)sum 1/|j| = O(1), absolute.
dz:prop2.1#small-j-bound | CHANGE: SOURCE_CONCLUSION/NOTE wrong: "(hence also |j|<=M_{l1}^{3/2} since M_{l1}<M^5)". M_{l1}<M^5 gives M_{l1}^{3/2}<M^{15/2}, not M^5. Conclusion should be: (1/M) sum_{0<|j|<=M^{15/2}} 1/|j| <= C (absolute; trivially 2(1+7.5 log M)/M). Both uses (trivial case |j|<M_{l0}^{3/2}<N<M^5; and |j|<=M_{l1}^{3/2}) then follow.
dz:prop2.1#choose-l1 | CHANGE: SOURCE_CONCLUSION: record printed dichotomy "M^5>N (trivial) / otherwise exists l1<l0 with M^4<~M_{l1}<M^5" (L618-L622); the extractor's rewritten dichotomy on M_{l0}^{3/2}<=M^{15/2} is the repaired one. GAP IS REAL, description correct: N>=M^5 gives only M_{l0}>~(delta N)^{2/3}/M; at N~M^5, M_{l0}<~M^{10/3}<M^4, so no l1<l0 with M_{l1}>=cM^4 exists, while the printed "otherwise" asserts it. The correct dichotomy is M_{l0}<M^5 (then |j|<M_{l0}^{3/2}<M^{15/2}, trivial) versus M_{l0}>=M^5 (then l1 := largest l with M_l<M^5 satisfies M_{l1}>~M^4 by (12), provided the first numerator a_k<M^5; if a_k>=M^5 then M^4<=D, a bounded case). Also add the endpoint overlap note: closed ranges M_l^{3/2}<=|j|<=M_{l+1}^{3/2} overlap at endpoints.
dz:prop2.1#convergent-approx | ACCEPT
dz:prop2.1#shift-bound | ACCEPT
dz:prop2.1#Cl-count | CHANGE: (a) REMOVE DEPS dz:prop2.1#choose-l1 and its EDGE: the count (L/M_l+1)(2 eps M_l+1)<~L eps needs only M_{l+1}^{3/2}>=M_l and eps M_l=M^{1/2}M_l^{1/2}>=1, both automatic; "M_l>=M^4>=M needed" is false. (b) add DEPS ext:niven1966 for gcd(c_l,M_l)=1 (cf-ratio does not state it) or extend cf-ratio. (c) C_l is DEFINED here but consumed by frac-stability and error-block: factor out a definition node (see proposed dz:prop2.1#Cl-def) and depend on it. (d) SOURCE_QUANTIFIERS add "for every real u" (bounds are uniform in u). Gap description correct.
dz:prop2.1#frac-stability | CHANGE: add DEPS dz:prop2.1#Cl-def (the constant K in C_l must be >=2*the shift-bound constant: this is a shared-constant coordination, record it); SOURCE_QUANTIFIERS add "for every real u".
dz:prop2.1#error-block | CHANGE: SOURCE_QUANTIFIERS add "for every real u"; DEPS add dz:prop2.1#Cl-def. Also uses elementary sum_{block}1/|j|<~log(M_{l+1}/M_l)<~log M<=M^{1/2}; strict vs closed range note.
dz:prop2.1#error-sum | ACCEPT
dz:prop2.1#residue-harmonic | ACCEPT. GAP IS REAL and correctly described. Independently verified: for class r mod m (m=M_l, L=m^{3/2}) pairing j=am+r (a>=a0) with j'=r-(a+1)m gives terms (m-2r)/((am+r)((a+1)m-r))=O(1/(a^2 m)); summed over a>=~m^{1/2} gives O(m^{-3/2}); plus O(1/L)=O(m^{-3/2}) boundary terms at P and the lower cutoff. One-sided partial sums are only O(m^{-1} log(P/L)), unbounded in P, so both signs are essential (printed text never says this). The class r=0 cancels exactly by j->-j. Printed statement has both signs of j (|j|), so no hypothesis is added by the node.
dz:prop2.1#main-block | CHANGE: SOURCE_QUANTIFIERS add "for every real u" (u arbitrary; the class weights {u+c_l r/M_l}<=1).
dz:prop2.1#main-sum | ACCEPT
dz:prop2.1#eq11 | CHANGE: (a) the final assembly "By putting everything together we conclude that (11) holds" (L856) hides a substantive bridge: (11)'s range is split as far part | near part; near part = (j-sum)+O(1); j-sum split into |j|<=M_{l1}^{3/2} (small-j) and blocks l1..l0-1, each block = (N_{k-1}/N-term) = (c_l/M_l-term) + error; and the printed trivial case (M^5>N) bypasses l1. Add a NOTE "SOURCE_GAP: block decomposition and case split not written" or a step node. (b) add DEPS on the missing regime nodes (#A-empty, below). (c) CONSTANT_SCOPE should add "and alpha (a_1)". (d) uniformity in u must be stated (u from near-rewrite).
dz:prop2.1#exp-sum-bounded | ACCEPT (gap real: DZ never state |exp(sum z_n)|~1; |exp w|=exp(Re w), w=-t*Sigma'+O(1), t real.)
dz:prop2.1#assembly | CHANGE: (a) add DEPS dz:prop2.1#ratio-identity (ratio=|1+z_n| for the A group and the identity for the ratio over n not n_i; est8/A-product-exp state the products, the identity itself is there). (b) add DEPS on the small-N and A-empty regime nodes (below) so the regime 100<N<200 and N delta<=100 are discharged, not just mentioned in NOTE. (c) the partition [1,N]={n_i} + {n!=n_i, ||.||>=delta} + A has equality overlap at ||.||=delta between (8)'s "<=" and A's "<delta"; harmless but note.
dz:prop2.1 | ACCEPT. Source fields reconstructed from PDF p.153 and compared with the frozen statement: hypotheses (alpha in (0,1) irrational, E,D with (3), 0<delta<1/100, k in E odd, N_k>100, x in [0,1], (4) with first clause ||x||/N>=delta/N), quantifier order (alpha,E,D,delta; exists c1,c2>0; all k; all x) and conclusion c2<=prod<=c1 match the frozen Lean. Deviations from print, all author-approved (D-2..D-4) and flagged in NOTE: (3) with j from 1 (print has no lower limit); E not required infinite / D not D(alpha) (more general). CONSTANT_SCOPE reading "alpha,E,D,delta" is an interpretation of "fundamental parameters introduced in the proof of Thm 1.4" (txt L128, L918: D, alpha, beta, A, B, F, eps_i, c1,c2, d, m, gamma) - say so in NOTE. FROZEN_* fields match manifest/frozen-anchors.json exactly.

## 2. Coverage items (51)
cov:dz-notation | ACCEPT
cov:dz-conj1.1 | ACCEPT
cov:dz-def1.2 | ACCEPT
cov:dz-thm1.3 | ACCEPT
cov:dz-thm1.4 | ACCEPT
cov:dz-conv-asymp | CHANGE: REASON says the implicit-constant convention is "recorded in the root NOTE and CONSTANT_SCOPE" but this item (L124-L130) is the only place that defines the dependence rule ("depend on the (harmless) fundamental parameters introduced in the proof of Theorem 1.4"); change DISPOSITION to NODE dz:prop2.1 (CONSTANT_SCOPE) and state that the reading alpha,E,D,delta is an author-approved interpretation (the printed list L918 is D, alpha, beta, A, B, F, eps_1..3, c1, c2, d, m, gamma).
cov:dz-setup | ACCEPT
cov:dz-eq2 | ACCEPT
cov:dz-ref7 | ACCEPT (second citation "See [7] for details" at L553 is inside cov:dz-ai; make that explicit: it is a use site of ext:niven1966 not currently an edge of ai-bound)
cov:dz-eq3 | ACCEPT
cov:dz-Mk | ACCEPT
cov:dz-prop2.1 | ACCEPT
cov:dz-rem2.2 | CHANGE: KIND heading -> remark/claim (it states N-independence, a quantifier fact, recorded in root CONSTANT_SCOPE).
cov:dz-p-start | ACCEPT
cov:dz-eq6 | ACCEPT
cov:dz-n_i | CHANGE: DISPOSITION add NODE dz:prop2.1#small-N (proposed) for the regime the print ignores.
cov:dz-eq7 | ACCEPT
cov:dz-ratio | ACCEPT
cov:dz-harm | ACCEPT
cov:dz-eq8 | ACCEPT
cov:dz-setA | ACCEPT
cov:dz-eq9 | ACCEPT
cov:dz-A-1/10 | ACCEPT
cov:dz-easy | ACCEPT
cov:dz-zn | ACCEPT
cov:dz-zn2 | ACCEPT
cov:dz-prodexp | ACCEPT
cov:dz-t | ACCEPT
cov:dz-taylor | ACCEPT
cov:dz-rewrite | ACCEPT
cov:dz-eq11 | ACCEPT
cov:dz-pinv | ACCEPT
cov:dz-ai | CHANGE: DISPOSITION fine; REASON add "uses ext:niven1966 recurrence; i=1 case outside j>=1 reading".
cov:dz-rho | ACCEPT
cov:dz-eq12 | ACCEPT
cov:dz-l0 | CHANGE: DISPOSITION add NODE dz:prop2.1#A-empty (proposed): L570-L574 are silent on N delta<=100 and on empty base case.
cov:dz-far | ACCEPT
cov:dz-near | ACCEPT
cov:dz-trivial | ACCEPT
cov:dz-conv | ACCEPT
cov:dz-shift | ACCEPT
cov:dz-Cl | CHANGE: DISPOSITION NODE dz:prop2.1#Cl-def (proposed), dz:prop2.1#Cl-count, dz:prop2.1#frac-stability.
cov:dz-errblock | ACCEPT
cov:dz-eq13 | ACCEPT
cov:dz-errsum | ACCEPT
cov:dz-mainblock | ACCEPT
cov:dz-mainsum | ACCEPT
cov:dz-final | ACCEPT
cov:dz-cor2.3 | ACCEPT (out of scope per ruling S-1; no Prop 2.1 step uses it)
cov:dz-thm1.4-proof | ACCEPT
cov:dz-refs | ACCEPT

## 3. Missing nodes (full schema blocks)

NODE: dz:prop2.1#Cl-def
KIND: definition
TITLE: Definition of C_l (with its constant K)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#Cl-def@L662-L670
PROOF_SOURCE: -
CONTRACT_ID: dz.prop21.Cl-def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u real; l1<=l<=l0-1
SOURCE_QUANTIFIERS: u, l
SOURCE_CONCLUSION: C_l := {j : M_l^{3/2}<=|j|<=M_{l+1}^{3/2}, ||u+c_l j/M_l|| >~ M^{1/2} M_l^{-1/2}} (the implicit constant K is unspecified in print)
CONSTANT_SCOPE: K absolute, must be chosen >= 2*(constant of dz:prop2.1#shift-bound); one K shared by Cl-count and frac-stability
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): print says ">~" without constant; Cl-count counts the complement with "<~" and frac-stability needs ">=K eps" with K above the shift-bound constant, so the constant is a shared witness.

NODE: dz:prop2.1#small-N
KIND: step
TITLE: Regime 100<N<200: all n are near indices; no 200 distinct n_i exist
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#window@L245-L258
PROOF_SOURCE: -
CONTRACT_ID: dz.prop21.small-N
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 with 100<N<200
SOURCE_QUANTIFIERS: fixed k, delta, x
SOURCE_CONCLUSION: every n in [1,N] has ||x-np/N||<=100/N (window length 200/N>1); the near group is all N indices, A and the group {n not n_i, ||.||>=delta} are empty; prod_{n<=N}|e(x)-e(alpha n)| / |e(Nx)-1| is between c_delta^N and C_delta^N with N<200, constants depending on delta
CONSTANT_SCOPE: delta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#root-product-size
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267 | same per-factor perturbation estimate as (7), now for N<200 factors
EDGE: dz:prop2.1#root-product-size | source/demeter-zaharescu-2012-jmaa.extracted.txt#proof-prop2.1@L221-L230 | benchmark product
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): not in print; the anchor hypotheses (N_k>100 only) require it. N=200 and N>200 give exactly 200 distinct n_i, so only 101<=N<=199 is concerned.

NODE: dz:prop2.1#A-empty
KIND: step
TITLE: If N delta<=100 then A is empty and (11)/Taylor sums vanish
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574
PROOF_SOURCE: -
CONTRACT_ID: dz.prop21.A-empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1
SOURCE_QUANTIFIERS: fixed k, delta, x
SOURCE_CONCLUSION: A={n!=n_i: ||x-np/N||<delta} requires 100/N<||.||<delta, hence is empty when N delta<=100; also, when N delta>100 but M_1^{3/2}>=N delta, the near range of near-rewrite is empty (l0 base case M_0:=1) and far-part alone gives (11)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#window, dz:prop2.1#A-small
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | n not n_i means ||.||>100/N
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#l0@L570-L574 | definition of A
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): print never treats these cases; choose-l0, eq11, exp-sum-bounded, assembly should depend on it.

## 4. Counts
Nodes reviewed: 46 -> ACCEPT 19, CHANGE 27, DISPUTE 0 (several ACCEPTs carry minor NOTE remarks).
Coverage items: 51 -> ACCEPT 45, CHANGE 6.
Proposed new nodes: 3 (Cl-def, small-N, A-empty).
