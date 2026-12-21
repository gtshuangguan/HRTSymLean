# Extraction packet slice-D (DZ Prop 2.1)

CORPUS: source/demeter-zaharescu-2012-jmaa.extracted.txt (+ PDF pages index 1-5 = journal pp.152-156); line locators are into the .extracted.txt

## Nodes

NODE: ext:niven1966
KIND: external
TITLE: Niven-Zuckerman: basic continued-fraction facts (DZ ref [7])
STATEMENT_SOURCE: external:niven1966#continued-fractions
PROOF_SOURCE: -
CONTRACT_ID: ext.niven1966
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha irrational
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: standard facts: convergents p_k/N_k, p_i=a_i p_{i-1}+p_{i-2}, N_i=a_i N_{i-1}+N_{i-2}, N_k<=N_{k+1}, gcd(p_k,N_k)=1, abs(alpha-p_k/N_k)<=1/(N_k N_{k+1}), relation (2), convergent approximation abs(x-c_l/M_l)<=1/(M_l M_{l+1}), reciprocal convergents shift index by one
CONSTANT_SCOPE: none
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
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: DZ cite [7] 'for details' (L151) and 'See [7]' (near L553). Reference list entry [7] is on PDF page index 8 (omitted from the txt extraction). Used for the standard facts listed; the exact statements used are named in each consuming step.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
SOURCE_QUANTIFIERS: k>=1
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited standard fact.

NODE: dz:eq3
KIND: claim
TITLE: Existence of infinite E and constant D with (3)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq3@L152-L160
PROOF_SOURCE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: dz:eq1
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#def-Mk@L161-L162 | M_k>=1 'of course' follows from (1) and N_{k+1}>=N_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#roots-of-unity
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#roots-of-unity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L221-L230 | the benchmark product equals abs(e(Nx)-1), whose size is then estimated
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: dz:eq1
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L231-L244 | multiply (1) by n<=N and use N_{k+1}>=N_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
SOURCE_CONCLUSION: set I={n in [1,N]: dist(x-np/N,Z)<=100/N}; for the n_i the bound dist(x-n_i p/N,Z)<=100/N holds; all other n have dist>100/N
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L245-L258 | points np/N mod 1 are distinct grid points j/N, so counting grid points in a window of length 200/N bounds the number of n_i
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): DZ say 'let 1<=n_1..n_200<=N be such that ...' as if exactly 200 indices exist. For N>200 the closed window of length 200/N around x contains exactly 200 grid points j/N (x is not itself a grid point by (4), third clause). For 100<N<=200 (allowed by the hypothesis N_k>100) the window covers a whole period, there are only N<200 indices, and every n qualifies; the later arguments (A=empty; distances>=100/N) then degenerate, and this regime needs a separate (finite-range, constants depending on delta) treatment or a hypothesis N>200. Source never addresses it. Also later text uses 'n not equal n_i' for all n in I.

NODE: dz:prop2.1#est7
KIND: step
TITLE: (7): the 200 near factors have product ratio between delta^3 and delta^-1 up to constants
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#est7@L259-L267
CONTRACT_ID: dz.prop21.est7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: constants c<=C depending on delta: c <= prod_{i=1}^{200} abs(e(x)-e(alpha n_i))/abs(e(x)-e(n_i p/N)) <= C
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | abs(alpha n_i - n_i p/N)<=1/N bounds the perturbation of e(alpha n_i) against e(n_i p/N)
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | n_i are the near indices; number of factors is 200
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: printed '(7): delta^3 <~ prod <~ delta^-1' is not justified as written: each factor is >= c*delta and <= C/delta using abs(e(x)-e(n_i alpha))>=4 dist(x-n_i alpha,Z)>=4delta/N (second clause of (4)), abs(e(x)-e(n_i p/N))<=2pi*100/N, abs(e(x)-e(n_i p/N))>=4delta/N (third clause of (4)), perturbation <=2pi/N; product of 200 factors gives delta^200-type exponents with universal constants^200. The final claim ~_delta 1 is unaffected since constants may depend on delta.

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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ineq6, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ineq6 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L300-L316 | numerator abs(1-e(alpha n-np/N))<=2pi/N from (6)
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L300-L316 | n not equal n_i means dist(x-np/N,Z)>100/N so denominator abs(e(y)-1)>=4*dist(y,Z) is not small
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#coprime-perm, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L355 | the points np/N mod 1 are N distinct grid points, so at most two lie in each interval of length 1/N at a given distance from x
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L355 | excluded n_i leave only distances >=100/N from x
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ratio-identity, dz:prop2.1#harmonic-sum
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ratio-identity | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | abs(1+z_n) factors with abs(z_n)<1/2
EDGE: dz:prop2.1#harmonic-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | sum of abs(z_n) bounded by 10*C*log(1/delta), exponentiated via 1+t<=e^t (upper) and e^{-10t}<=1-t, 0<t<1/2 (lower)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): displayed numerics '2n/(N^2 M) / (100/(2N)) < 1/10' do not follow literally from (9) (numerator should carry 2*2pi, denominator pi*100/N); the final inequality <1/10 still holds (about 4n/(100 N M)<=1/25). Also A is empty unless N delta>100.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: dz:prop2.1#log-elem, dz:prop2.1#zn-square-sum, dz:prop2.1#A-small
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#log-elem | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | apply the two-sided bound to each z_n and multiply
EDGE: dz:prop2.1#zn-square-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | total exponent error sum abs(z_n)^2 is O(1)
EDGE: dz:prop2.1#A-small | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | hypothesis abs(z_n)<1/10
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
DEPS: dz:prop2.1#coprime-perm, dz:prop2.1#taylor
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#coprime-perm | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | substitute m=np mod N (bijection), so {np/N}=m/N and original n equals m*=p^-1 m mod N
EDGE: dz:prop2.1#taylor | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | rewrites the main term produced by the Taylor step
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): index range conventions ('delta >= abs(x-n/N) >= 100/N' with closed endpoints and real distance, versus A defined with strict dist<delta and n not n_i; residue 0 versus N; n* in 1..N) are not reconciled; boundary terms are O(1) in the later normalization. Uses (10) to replace dist by abs.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:eq1, dz:Mk
ROUTES: -
ROUTE_FOR: -
EDGE: dz:eq1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L552-L558 | (1) gives M >= N_{k+1}/N_k
EDGE: dz:Mk | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L552-L558 | M=M_k definition
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'Due to (3) we have a_i <~ DM' is not derived. Derivation: a_i<=N_i/N_{i-1} (recurrence N_i=a_i N_{i-1}+N_{i-2}); with (3) for j=i-1<=k: N_{j+1}/N_j <= D N_{k+1}/N_k (taking the reciprocal in (3)) and N_{k+1}/N_k<=M by (1). Consumes the hypothesis k in E with D satisfying (3) (statement hypothesis of dz:prop2.1, not an existence node). Index range 'i<=k+1' with j from 1.

NODE: dz:prop2.1#cf-ratio
KIND: step
TITLE: N/p^-1 = N_k/N_{k-1} = [a_k,...,a_1] via rho_i=N_i/N_{i-1}=a_i+1/rho_{i-1}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#cf-ratio@L559-L565
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#cf-ratio@L559-L565
CONTRACT_ID: dz.prop21.cf-ratio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: rho_i=N_i/N_{i-1} satisfies rho_i=a_i+1/rho_{i-1}, rho_1=a_1; hence N/p^{-1} = N_k/N_{k-1} = [a_k,a_{k-1},...,a_1] as a regular continued fraction, with last convergent N_k/N_{k-1}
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Recurrence display is cited from [7]; the identification with the reversed continued fraction is stated without argument. SOURCE NOTATION CLASH: later 'M_l/c_l' denote the convergents of N/p^-1 (numerators M_l, denominators c_l, so M_k=N) and are not the earlier M_k:=1/(N_k^2 abs(alpha-p_k/N_k)); the M in 'M^5', 'M^4' is the earlier M.

NODE: dz:prop2.1#eq12
KIND: step
TITLE: (12): M_{l+1} <~ M M_l for l<=k (convergent numerators of N/p^-1)
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq12@L566-L569
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#eq12@L566-L569
CONTRACT_ID: dz.prop21.eq12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for 0<=l<=k-1: M_{l+1} <= C*D*M*M_l where M_l/c_l are the convergents of N/p^{-1}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#ai-bound, dz:prop2.1#cf-ratio
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#ai-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L566-L569 | all partial quotients of N/p^-1 are a_1..a_k <~ DM
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L566-L569 | convergents of the reversed continued fraction satisfy M_{l+1}=a_{k-l}M_l+M_{l-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: dz:prop2.1#cf-ratio
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | recurrence M_i=a M_{i-1}+M_{i-2} with partial quotient a>=1 (all a_i are positive integers)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): inequality displayed with no derivation (a_i>=1, M_{i-1}>=M_{i-2}); initial indices not specified.

NODE: dz:prop2.1#choose-l0
KIND: step
TITLE: Choice of l0: N delta/M^{3/2} <~ M_{l0}^{3/2} < N delta
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l0@L570-L574
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l0@L570-L574
CONTRACT_ID: dz.prop21.choose-l0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: if N delta>100 there is l0 with C*N*delta/M^{3/2} <= M_{l0}^{3/2} < N delta
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#eq12
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L570-L574 | (12) means consecutive M_l grow at most by factor <~ M, so the largest l with M_l^{3/2}<N delta satisfies M_{l0+1}^{3/2}>=N delta, giving the lower bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): existence needs M_0=1 (or M_1=a_k) < N delta, and l0<k (M_k=N, N^{3/2}>=N delta). With only N>100 and delta<1/100, N delta can be <1, so l0 may not exist; the case N delta<=100 is exactly the case A empty, where (11) is vacuous - never said. Also 'this is possible due to (12)' is the whole justification.

NODE: dz:prop2.1#far-part
KIND: step
TITLE: Far part of the sum in (11) is <~_delta 1
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#far-part@L574-L606
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#far-part@L574-L606
CONTRACT_ID: dz.prop21.far-part
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M)*abs(sum_{n in [1,N], abs(x-n/N)>=M_{l0}^{3/2}/N} (n*/N)/(Nx-n)) <= C_delta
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'Reasoning as before' (grouping integer n by i=abs(Nx-n) with n*/N<=1) and the final step (log M+log(1/delta))/M <=_delta 1 not written out.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): 'can be written as ... + O(1), where u is irrelevant' is asserted. Needs: j=n-n0 with n0 nearest integer to Nx so Nx-n=-(j-theta), abs(theta)<=1/2, u=N_{k-1} n0/N mod 1; replacement of 1/(j-theta) by 1/j costs sum 1/j^2 over j (O(1)) after dropping terms abs(j)<100 (the range excludes abs(x-n/N)<100/N) and the j=0 term, which the displayed formula leaves undefined; sign convention.

NODE: dz:prop2.1#small-j-bound
KIND: step
TITLE: (1/M) sum_{0<abs(j)<R} 1/abs(j) = O(1) for R<=M^5
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#small-j-bound@L618-L624
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#small-j-bound@L618-L624
CONTRACT_ID: dz.prop21.small-j-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M>=1
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: (1/M) sum_{0<abs(j)<=M^5} 1/abs(j) <= C (hence also for ranges abs(j)<=M_{l1}^{3/2} with M_{l1}<M^5)
CONSTANT_SCOPE: C absolute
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
NOTE: Trivial harmonic bound 2(1+5 log M)/M; fractional-part numerators are bounded by 1. SOURCE_GAP (minor): j=0 term excluded silently.

NODE: dz:prop2.1#choose-l1
KIND: step
TITLE: Case split and choice of l1<l0 with M^4 <~ M_{l1} < M^5
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l1@L618-L624
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#choose-l1@L618-L624
CONTRACT_ID: dz.prop21.choose-l1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: either M_{l0}^{3/2}<=M^{15/2} (then the near sum is O(1) by small-j-bound) or there is l1<l0 with c M^4<=M_{l1}<M^5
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): DZ split on 'M^5>N' versus 'otherwise l1 exists'. If N>=M^5 but N delta is not much larger than M^5 then M_{l0}<~(N delta)^{2/3}<M^4 and no l1<l0 with M_{l1}>=M^4 exists; the correct dichotomy is on M_{l0} (or M_{l0}^{3/2} vs M^5), not on N. Also 'M^4 <~ M_{l1}' lower constant depends on D via (12).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): the index shift 'lth convergent of p^-1/N is c_{l-1}/M_{l-1}' is asserted ('It is known'), and the last convergent equals p^-1/N.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: with C_l={M_l^{3/2}<=abs(j)<=M_{l+1}^{3/2}: dist(u+c_l j/M_l,Z) >~ M^{1/2}M_l^{-1/2}}: card of block minus C_l <= C*M_{l+1}^{3/2} M^{1/2} M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#cf-ratio, dz:prop2.1#choose-l1, dz:prop2.1#eq12
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#cf-ratio | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | gcd(c_l,M_l)=1 for convergents so j->c_l j mod M_l is a bijection on residues
EDGE: dz:prop2.1#choose-l1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | l>=l1 gives M_l>=M^4>=M, needed to dominate the additive error terms in the count
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | M_{l+1}<~M M_l relates block length to M_l
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (substantive): 'It follows that' with no argument. Needs coprimality of c_l, M_l, counting j in a window of length L with dist(u+c_l j/M_l,Z)<=eps is <=(L/M_l+1)(2 eps M_l+1), and verifying this is <~ L eps using L>=M_l^{3/2}, eps=M^{1/2}M_l^{-1/2}, M_l>=M. The definition of C_l uses '>~' with an unspecified constant (must be at least twice the constant in shift-bound).

NODE: dz:prop2.1#frac-stability
KIND: step
TITLE: For j in C_l: abs({u+N_{k-1}j/N}-{u+c_l j/M_l}) <~ M^{1/2}M_l^{-1/2}
STATEMENT_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#frac-stability@L682-L708
PROOF_SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#frac-stability@L682-L708
CONTRACT_ID: dz.prop21.frac-stability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting of dz:prop2.1 (k in E odd, N=N_k>100, 0<delta<1/100, x in [0,1] with (4), p=p_k, M=M_k)
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: for j in C_l: abs({u+N_{k-1}j/N}-{u+c_l j/M_l}) <= C*M^{1/2}M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#shift-bound
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#shift-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L682-L708 | perturbation of the argument by <~ M^{1/2}M_l^{-1/2} while the distance of u+c_l j/M_l to Z is >~ the same scale, so the fractional parts do not jump
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
SOURCE_CONCLUSION: abs(sum_{M_l^{3/2}<abs(j)<M_{l+1}^{3/2}} {u+N_{k-1}j/N}/j - sum {u+c_l j/M_l}/j) <= C*M^2 M_l^{-1/2}
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#Cl-count, dz:prop2.1#frac-stability, dz:prop2.1#eq12
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#Cl-count | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | terms with j outside C_l: count times 1/M_l^{3/2}
EDGE: dz:prop2.1#frac-stability | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | terms with j in C_l: sum of difference times 1/abs(j)
EDGE: dz:prop2.1#eq12 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L741-L778 | M_{l+1}^{3/2}/M_l^{3/2}<=(C M)^{3/2} gives M^{3/2}M^{1/2}=M^2 and log(M_{l+1}/M_l)<~log M<=M^{1/2}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (minor): the harmonic sums over C_l (M^{1/2}M_l^{-1/2} log M) and over the complement (count/M_l^{3/2}) are summarized in one display.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
SOURCE_QUANTIFIERS: fixed k, delta, x as in dz:prop2.1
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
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
CONSTANT_SCOPE: implicit constants depend only on delta and on alpha via D=D(alpha) (and E); independent of k, N, M, x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: dz:prop2.1#far-part, dz:prop2.1#near-rewrite, dz:prop2.1#choose-l1, dz:prop2.1#small-j-bound, dz:prop2.1#error-sum, dz:prop2.1#main-sum
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#far-part | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L574-L606 | contributes the part abs(x-n/N)>=M_{l0}^{3/2}/N
EDGE: dz:prop2.1#near-rewrite | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L607-L617 | rewrites the rest as a sum over j
EDGE: dz:prop2.1#choose-l1 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | splits the j-range at M_{l1}^{3/2} (or trivial case)
EDGE: dz:prop2.1#small-j-bound | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L618-L624 | abs(j)<=M_{l1}^{3/2} part is O(1)
EDGE: dz:prop2.1#error-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L779-L787 | replacement of N_{k-1}/N by c_l/M_l costs O(1) in total
EDGE: dz:prop2.1#main-sum | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L836-L856 | the c_l/M_l sums are O(1) in total
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Labeled target display; closes with 'By putting everything together we conclude that (11) holds'. Constant depends on delta (far part) and on D (via (12)). Note: in the l0 undefined regime (A empty) (11) is vacuous.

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
DEPS: dz:prop2.1#taylor, dz:prop2.1#reindex, dz:prop2.1#eq11, dz:prop2.1#t-and-eq10
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#taylor | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L510 | sum z_n = -t*Sigma' + O(1) with Sigma' the n*-sum (after reindexing)
EDGE: dz:prop2.1#reindex | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L511-L549 | identifies Sigma' with the sum in (11)
EDGE: dz:prop2.1#eq11 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L550-L550 | abs(t*Sigma')=M abs(t)*(1/M)abs(Sigma')<=C by M abs(t)=1
EDGE: dz:prop2.1#t-and-eq10 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L469-L483 | M abs(t)=1, t real so exponent is real and abs(exp(w))=exp(Re w)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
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
DEPS: dz:prop2.1#root-product-size, dz:prop2.1#est7, dz:prop2.1#est8, dz:prop2.1#A-product-exp, dz:prop2.1#exp-sum-bounded, dz:prop2.1#window
ROUTES: -
ROUTE_FOR: -
EDGE: dz:prop2.1#root-product-size | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L197-L230 | benchmark prod abs(e(x)-e(np/N)) = abs(e(Nx)-1) ~_delta 1
EDGE: dz:prop2.1#est7 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L259-L267 | ratio over the n_i group
EDGE: dz:prop2.1#est8 | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L317-L356 | ratio over the group n not n_i, dist>=delta
EDGE: dz:prop2.1#A-product-exp | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L439-L468 | ratio over the group A reduces to abs(exp(sum z_n))
EDGE: dz:prop2.1#exp-sum-bounded | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L484-L856 | abs(exp(sum z_n)) ~ 1
EDGE: dz:prop2.1#window | source/demeter-zaharescu-2012-jmaa.extracted.txt#use@L245-L258 | partition [1,N]={n_i} + {n not n_i, dist>=delta} + A
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: DZ never state the final multiplication of the four ratios (n_i group, dist>=delta group, A group, benchmark product) nor that N-independence of the constants follows because each bound is uniform in N and x; also the case N<=200 / A empty (see window, choose-l0). Remark 2.2 (constant independent of N) is recorded in CONSTANT_SCOPE of the root.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: FROZEN anchor DZProp21_v1. Printed (3) takes j<=k without lower limit; frozen reading j from 1 (decision D-2..D-4). Remark 2.2: constants c1,c2 independent of N (and k, x). Implicit constants in DZ ('no parameter specified') depend on 'fundamental parameters of Thm 1.4' i.e. alpha, E, D; frozen statement makes this explicit. Hypothesis (3) (k in E) is consumed inside ai-bound, not through the existence node dz:eq3.

## Coverage items

## Inventory

ITEM: cov:dz-notation
KIND: heading
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-notation@L72-L72
DISPOSITION: EXCLUDED
REASON: notation [x],{x},dist-to-integer in intro; consumed inline (distInt frozen def)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-conj1.1
KIND: claim
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conj1.1@L55-L70
DISPOSITION: EXCLUDED
REASON: Conjecture 1.1, outside Prop 2.1 closure (S-1 scope)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-def1.2
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-def1.2@L73-L75
DISPOSITION: EXCLUDED
REASON: Definition 1.2 of (2,2) configuration, not used by Prop 2.1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-thm1.3
KIND: theorem
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.3@L76-L100
DISPOSITION: EXCLUDED
REASON: Theorem 1.3 (earlier result of [2]), not used by Prop 2.1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-thm1.4
KIND: theorem
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.4@L113-L123
DISPOSITION: EXCLUDED
REASON: Theorem 1.4 main theorem; out of scope (S-1); Prop 2.1 does not use it
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-conv-asymp
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conv-asymp@L124-L130
DISPOSITION: EXCLUDED
REASON: notation A<~B, ~_p, e(x), |A|; frozen e/distInt; implicit-constant convention recorded in the root NOTE and CONSTANT_SCOPE
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-setup
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-setup@L131-L146
DISPOSITION: NODE dz:eq1
REASON: display (1), with irrationality and kth convergent setup
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq2
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq2@L147-L150
DISPOSITION: NODE dz:eq2
REASON: display (2)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-ref7
KIND: citation
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ref7@L151-L151
DISPOSITION: NODE ext:niven1966
REASON: citation [7] (Niven-Zuckerman) for continued-fraction facts
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq3
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq3@L152-L160
DISPOSITION: NODE dz:eq3
REASON: existence claim of E, D and display (3)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-Mk
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-Mk@L161-L162
DISPOSITION: NODE dz:Mk
REASON: definition of M_k and 'M_k>=1'
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-prop2.1
KIND: proposition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-prop2.1@L167-L195
DISPOSITION: NODE dz:prop2.1
REASON: Proposition 2.1 with displays (4), (5)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-rem2.2
KIND: heading
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rem2.2@L196-L196
DISPOSITION: NODE dz:prop2.1
REASON: Remark 2.2: N-independence of constants, recorded in CONSTANT_SCOPE of the root
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-p-start
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-p-start@L197-L230
DISPOSITION: NODE dz:prop2.1#coprime-perm, dz:prop2.1#roots-of-unity, dz:prop2.1#root-product-size
REASON: benchmark product identity and ~_delta 1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq6
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq6@L231-L244
DISPOSITION: NODE dz:prop2.1#ineq6
REASON: display (6)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-n_i
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-n_i@L245-L258
DISPOSITION: NODE dz:prop2.1#window
REASON: choice of n_1..n_200
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq7
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq7@L259-L267
DISPOSITION: NODE dz:prop2.1#est7
REASON: display (7)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-ratio
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ratio@L268-L316
DISPOSITION: NODE dz:prop2.1#ratio-identity
REASON: ratio identity and <1/2 bound
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-harm
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-harm@L317-L355
DISPOSITION: NODE dz:prop2.1#harmonic-sum
REASON: sum log(1/delta) bound
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq8
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq8@L317-L356
DISPOSITION: NODE dz:prop2.1#est8
REASON: display (8)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-setA
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-setA@L357-L375
DISPOSITION: NODE dz:prop2.1#A-small
REASON: definition of A
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq9
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq9@L376-L376
DISPOSITION: NODE dz:prop2.1#eq9
REASON: display (9)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-A-1/10
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-A-1/10@L377-L395
DISPOSITION: NODE dz:prop2.1#A-small
REASON: abs(z_n)<1/10 estimate
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-easy
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-easy@L396-L412
DISPOSITION: NODE dz:prop2.1#log-elem
REASON: 'It is easy to check' inequality for abs((1+z)/e^z)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-zn
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-zn@L413-L428
DISPOSITION: NODE dz:prop2.1#zn-bound
REASON: bound for abs(z_n)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-zn2
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-zn2@L429-L438
DISPOSITION: NODE dz:prop2.1#zn-square-sum
REASON: sum abs(z_n)^2
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-prodexp
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-prodexp@L439-L468
DISPOSITION: NODE dz:prop2.1#A-product-exp
REASON: product ~ abs(exp(sum))
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-t
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-t@L469-L483
DISPOSITION: NODE dz:prop2.1#t-and-eq10
REASON: t, M abs(t)=1 and display (10)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-taylor
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-taylor@L484-L510
DISPOSITION: NODE dz:prop2.1#taylor
REASON: Taylor step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-rewrite
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rewrite@L511-L549
DISPOSITION: NODE dz:prop2.1#reindex
REASON: rewrite with n*
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq11
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq11@L550-L550
DISPOSITION: NODE dz:prop2.1#eq11
REASON: display (11)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-pinv
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-pinv@L551-L551
DISPOSITION: NODE dz:prop2.1#pinv
REASON: p^-1=N_{k-1} for odd k
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-ai
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-ai@L552-L558
DISPOSITION: NODE dz:prop2.1#ai-bound
REASON: a_i<=DM from (3) and CF recurrences (recurrences cited to [7])
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-rho
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-rho@L559-L565
DISPOSITION: NODE dz:prop2.1#cf-ratio
REASON: rho_i recurrence and reversed continued fraction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq12
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq12@L566-L569
DISPOSITION: NODE dz:prop2.1#eq12
REASON: display (12)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-l0
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-l0@L570-L574
DISPOSITION: NODE dz:prop2.1#choose-l0
REASON: choice of l0
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-far
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-far@L574-L606
DISPOSITION: NODE dz:prop2.1#far-part
REASON: far part of the sum
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-near
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-near@L607-L617
DISPOSITION: NODE dz:prop2.1#near-rewrite
REASON: near part rewriting
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-trivial
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-trivial@L618-L624
DISPOSITION: NODE dz:prop2.1#small-j-bound, dz:prop2.1#choose-l1
REASON: trivial case and choice of l1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-conv
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-conv@L625-L644
DISPOSITION: NODE dz:prop2.1#convergent-approx
REASON: approximation by c_l/M_l
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-shift
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-shift@L632-L661
DISPOSITION: NODE dz:prop2.1#shift-bound
REASON: shift bound
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-Cl
KIND: definition
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-Cl@L662-L708
DISPOSITION: NODE dz:prop2.1#Cl-count, dz:prop2.1#frac-stability
REASON: definition of C_l, count and stability of fractional parts
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-errblock
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-errblock@L709-L778
DISPOSITION: NODE dz:prop2.1#error-block
REASON: block error
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-eq13
KIND: display
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-eq13@L779-L787
DISPOSITION: NODE dz:prop2.1#eq13
REASON: display (13)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-errsum
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-errsum@L779-L787
DISPOSITION: NODE dz:prop2.1#error-sum
REASON: sum of error terms
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-mainblock
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-mainblock@L788-L835
DISPOSITION: NODE dz:prop2.1#residue-harmonic, dz:prop2.1#main-block
REASON: residue-class sum and O(M_l^-1/2)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-mainsum
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-mainsum@L836-L856
DISPOSITION: NODE dz:prop2.1#main-sum, dz:prop2.1#eq11
REASON: summing over l and conclusion (11)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-final
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-final@L197-L856
DISPOSITION: NODE dz:prop2.1#exp-sum-bounded, dz:prop2.1#assembly
REASON: global assembly (never explicitly written by DZ)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-cor2.3
KIND: corollary
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-cor2.3@L858-L1110
DISPOSITION: EXCLUDED
REASON: Corollary 2.3 and later proof of Theorem 1.4: out of scope (ruling S-1); no Prop 2.1 step uses them
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-thm1.4-proof
KIND: proof-region
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-thm1.4-proof@L881-L1017
DISPOSITION: EXCLUDED
REASON: proof of Theorem 1.4: out of scope (S-1); not used by Prop 2.1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

ITEM: cov:dz-refs
KIND: citation
SOURCE: source/demeter-zaharescu-2012-jmaa.extracted.txt#dz-refs@L1111-L1120
DISPOSITION: EXCLUDED
REASON: bibliography; only [7] consumed (ext:niven1966)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: slice-D
REVIEWER: -

## Ambiguities, cross-slice references, suspected source gaps

Cross-slice / graph wiring
- dz:eq1, dz:eq2, dz:eq3 and dz:Mk are owned here. dz:eq3 (existence of E, D with (3)) is NOT a dependency of dz:prop2.1 (the frozen statement takes E, D with (3) as hypotheses). It is unreachable from the root; slice A's sec2#cf-setup (and prop2.1 citation L501) should list dz:eq3 (and dz:eq1/dz:eq2/dz:Mk) in DEPS so the reachability check passes.
- dz:prop2.1 is consumed by P (slice A, prop2.1 at L501 and Sec3/Sec6 via slice B). No P node is consumed by this slice.
- ext:niven1966 is a new external node (DZ ref [7], Niven-Zuckerman 1966, listed on PDF page index 8; missing from the .txt extraction). Not in the brief's canonical external list; orchestrator may rename.
- Corollary 2.3 and the proof of Theorem 1.4 are EXCLUDED (S-1); no Prop 2.1 step uses them. The brief asked for dz:cor2.3 only if used: not created.

Suspected source gaps (substantive, will block a literal formalization) - each also flagged SOURCE_GAP on the node
1. dz:prop2.1#window: "n_1..n_200" - exactly 200 indices exist only for N>200; for 100<N<=200 (permitted by N_k>100) the construction degenerates (all n qualify). Needs separate small-N treatment (finite regime) or a changed hypothesis. The frozen anchor has 100<N; the formalizer should handle N<=200 by a direct finite argument (constants may depend on delta, alpha, D).
2. dz:prop2.1#choose-l0 / #choose-l1: l0 exists only if N delta>1 (really when A is nonempty, N delta>100); DZ's case split "M^5>N versus otherwise choose l1<l0 with M^4<~M_{l1}<M^5" is wrong when N>=M^5 but M_{l0}<M^4; the correct split is on M_{l0} (or M_{l0}^{3/2} vs M^5).
3. dz:prop2.1#residue-harmonic: the claimed O(M_l^{-3/2}) bound for the class sums holds only through pairing j and -j (opposite residue classes); not stated.
4. dz:prop2.1#near-rewrite: "can be written as ... + O(1), u irrelevant" hides the shift by theta=Nx-n0, the j=0 term, and the cut at abs(j)<100.
5. dz:prop2.1#Cl-count: counting lemma (needs gcd(c_l,M_l)=1, M_l>=M, and a constant for C_l consistent with the shift bound).
6. dz:prop2.1#est7: printed exponents delta^3, delta^-1 are not justified for 200 factors; harmless since constants may depend on delta.
7. dz:eq3: existence of E, D asserted after "Since N_k<=N_{k+1}" with no proof (dichotomy on inf of N_j/N_{j+1}).
8. dz:prop2.1#assembly / #exp-sum-bounded: final multiplication and the passage from (11) to |exp(sum z_n)|~1 never written.
Minor gaps: M_k>=1 and M>=N_{k+1}/N_k unproved; coprimality of p_k, N_k; display constants after (9) ("2n/(N^2 M)", "100/(2N)") do not literally follow from (9); (10) justified only by "dist(x,Z)>=delta"; "easy to check" inequality; (9) elementary; M_l notation clash (M_l = convergent numerators of N/p^-1, M = M_k earlier); "reasoning as before" in far-part; boundary conventions in reindexing; (12) for each l<=k; (13) start indices.

Ambiguities
- Implicit constants: DZ say unspecified '<~' depends on "fundamental parameters introduced in the proof of Theorem 1.4"; for Prop 2.1 the frozen statement fixes alpha, E, D, delta. The far-part constant depends on delta, (12) constant on D.
- (3): printed "min_{j<=k}"; frozen anchor reads j from 1 (read as in P L484).
- (4) is a three-part hypothesis (dist(x,Z)>=delta; dist(x-n alpha,Z)>=delta/N; dist(x-n/N,Z)>=delta/N, 1<=n<=N); the frozen statement mirrors this. Consumption sites: root-product-size and window/est7 use clause 3, est7 uses clause 2, t-and-eq10 uses clause 1.
- Edges to the statement hypotheses (k odd, N>100, x in [0,1], (4)) are not modeled as nodes (EXTERNAL_POLICY: premises stay in the statement).
