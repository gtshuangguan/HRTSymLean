# Proof routes R-1 to R-7 (exact), HRTSymLean, 2026-12-21

Each route replaces a cited external result (or an n=1 duplicate) by an argument proved in Lean.
The frozen statements are unchanged. Graph closures per the global review (docs/audits) show what each route removes.

R-1. Theorem 3.1 := Theorem A with F = {-1,0,1}, b1 = b, b2 = -b (paper L265-L268 says this).
     Removes: Okoudjou-Pfander 2019 Thm 6 (statement not pinned in P), the n=1 copies of §2-§3,
     and DZ Thm 1.4 used for nonzero coefficients at L403-L404.

R-2. Linnell-free proof of Theorem A. Split on (a in Q?, v = ab in Q?):
     a irrational, v rational -> case (2) argument; a irrational, v irrational -> case (3) argument
     (b irrational is never used there); a rational, v irrational -> case (4); a, v rational -> both
     |P_n| and |Q| periodic, block cancellation gives a fixed positive lower bound against eq:L2decay.
     Lemma 4.3 replaced by: P_n not identically 0 and Q not identically 0 (else g = 0 a.e.);
     if exactly one of d1, d2 is 0 then |Q| is constant, handled by the periodic argument.
     Removes: Linnell 1999 from Theorem A, Theorem 3.1, Corollary B and the Λ_{α,β} corollary.

R-3. Boundedness of E(g,Λ3) (Prop 5.2(i)) from: span V finite-dimensional, ||π(λ)g|| = ||g|| > 0,
     and <π(λ)g, h> -> 0 as |λ| -> ∞ (STFT vanishes at infinity, ported from HRTLean).
     Removes: Okoudjou-Pfander 2019 Cor 2 from C.1-C.5.

R-4. (C1) and (C2) for lines in every direction via three unitary generators: chirp multiplication
     (vertical shear), dilation, and the L2 Fourier transform (rotation by 90°), plus translation of
     configurations. (C2): two points on a line are commensurable, so a (2,2) configuration is a case of
     Theorem A with F = {0,1} after normalizing the lines to vertical. (C1): reduce to pure modulations
     (elementary) or pure translations (Fourier).
     Removes: DZ 2012 Thm 1.4 and the collinear part of Heil-Ramanathan-Topiwala 1996 from C.2-C.5.

R-5. A.e. independence (C.5) without three-point HRT: Tonelli recursion over pairs, triples, quadruples,
     using only vertical-line independence (g times a nonzero exponential polynomial = 0 forces g = 0)
     and two-point independence (elementary). Removes: HRT 1996 three-point case and Linnell from C.5.

R-6. Corollary B: if the coefficient of T_s g vanishes, the relation already lives on the five-point set
     and Theorem 3.1 applies; if c2 = c3 = 0 then T_s g = c g forces |g| to be s-periodic, so g = 0.
     Removes: three-point independence and Okoudjou-Pfander 2019 Cor 4 from Corollary B.

R-7. Case (3) choice of n' (L996-L1003): use Mathlib's von Neumann mean ergodic theorem for the
     rotation by 1/v, or continuity of τ -> |S ∩ (c - S + τ)| plus density of {n/v}; whichever is cheaper.

After R-1..R-7 the only external inputs left are: DZ Proposition 2.1 (to be proved from DZ),
Niven-Zuckerman continued-fraction facts (in Mathlib or proved), and Besicovitch + Marstrand
(hypotheses of C.3 only, ruling S-3).
