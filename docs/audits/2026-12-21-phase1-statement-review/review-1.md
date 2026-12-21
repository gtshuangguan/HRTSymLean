# Statement review 1 (definitions + main theorems), Phase1Draft.lean

Checks run: transient Lean file /tmp/review1/T.lean. It showed `tfShift z g t =ᵐ e(z.2*t) * g(t - z.1)`, i.e. π(a,b)f(t)=e^{2πibt}f(t−a)=M_bT_a. It also showed `edist` on ℝ×ℝ is the max of the coordinate edists (sup metric), and that the Finset literals elaborate with real components.

## Definitions
- L2R: PASS. `Lp ℂ 2 volume`, complex valued.
- e: PASS. exp(2πi x), with coercions to ℂ correct.
- translation: PASS. `compMeasurePreserving (t-a)` gives g∘(·−a), a linear isometry on all of L², so T_a f(t)=f(t−a).
- modulation: PASS. toFun is the class of `t ↦ e(b t) f t` on the whole carrier. It is a linearIsometry (norm proof included), so it really is M_b.
- tfShift: PASS. `(modulation z.2).comp (translation z.1)` is M_b T_a with z=(time,freq). Verified a.e. formula as above.
- extensionFailureSet: PASS. {λ | π(λ)g ∈ span{π(z)g : z∈Λ₃}} matches Def 5.1 (L1604) exactly. No hypothesis on g or Λ₃ in the def. This is correct, and the card/nonzero hypotheses sit on the theorems.
- distInt: PASS. |x − round x| = dist(x,ℤ) (round is a nearest integer).
- BesicovitchCompactSubsets: PASS_WITH_NOTES. True classical fact: Besicovitch 1952 for closed/analytic sets, Davies/Howroyd more generally. It is stated for compact K ⊂ ℝ×ℝ and t ≥ 0. Mathlib `μH[t]` is unnormalised and uses the sup metric. This is bi-Lipschitz to Euclidean, so {μH=⊤}, {0<μH<⊤} and compactness are unchanged. Edge cases are fine. For t=0, K is infinite and a single point works. For t>2 the hypothesis is false, so it is vacuous. It is strong enough for L1730-1736: the paper needs 1<t<dimH E, μH[t]E=⊤ (Mathlib `hausdorffMeasure_of_lt_dimH`), E compact, and exactly this conclusion. Note: the quantification ranges over all compact K and t≥0, and the content is right, with no degenerate collapse.
- MarstrandSlicing: PASS_WITH_NOTES. True: Marstrand 1954 / Falconer Cor 7.10-7.12 / Mattila Thm 10.10. If K is compact in ℝ² with 0<𝓗^t(K)<∞, then dim K = t, and for positively many lines (a.e. direction) dim(K∩ℓ)=t−1. That gives an existing line. The case t=2 holds by Fubini (slices of positive length, dim 1). The Lean line `{x | ∃ s, x = p + s•v}`, v≠0, is an honest affine line. `dimH` is bi-Lipschitz invariant, and the sup metric restricted to a line is bi-Lipschitz to the Euclidean one. ENNReal.ofReal(t−1) is fine since t>1. The hypothesis 1<t≤2 is sufficient. The paper's argument needs t ≤ 2, which holds because dimH ⊆ℝ² ≤ 2. For L1740 the conclusion dim(K∩ℓ)=t−1>0 contradicts (C1) (≤3 points ⇒ dimH=0), so the strength is sufficient. Note: the Prop is a Lean `def … : Prop`, so being a hypothesis it is only as safe as its truth, and I believe it is true. A finer statement ("a.e. line") is not needed.

## Theorems
- thmA: PASS. Matches L234-244: F finite nonempty ⊂ ℤ, a≠0, b₁≠b₂, g≠0, Λ={(0,k):k∈F}∪{(a,b₁),(a,b₂)}. Points are (time,freq) = (0,k), (a,b_i). Elements are automatically distinct (a≠0, b₁≠b₂, k injective), so the Finset subtype family is the source family and independence is not weaker. Quantifier order matches (∀ F a b₁ b₂ g). Note: the source says "for every nonzero g" after fixing Λ; the Lean order is harmless since all are universal.
- thm31: PASS_WITH_NOTES. Λ₀={(0,0),(0,±1),(a,±b)}, ab≠0, g≠0, as at L847-850. The five points are pairwise distinct because a≠0, b≠0. Reads the conclusion about Λ₀, not the undefined Λ (ERRATA W-1). Consistent with R-1. Note: the docstring records the W-1 reading, which is good.
- corB: PASS. Source L289-297: g real-valued nonzero, four *distinct* points {(0,0),(0,1),(s,0),(a,b)} with abs≠0. `a*b*s ≠ 0` implies distinctness (s≠0 separates (s,0) from the (0,·), a≠0 separates (a,b), b≠0 separates (a,b) from (s,0)), so the hypotheses are equivalent to the source. "Real-valued" is encoded as `∀ᵐ t, (g t).im = 0`, the correct a.e. notion for an L² class. It is weaker than "∃ real representative" only in form, but equivalent.
- corCounterexampleConfig: PASS_WITH_NOTES. The Finset is exactly Λ_{α,β} (L307-L325); the four points are always distinct (α+1≠α, (β+1)/2≠β/2). The source gives no explicit hypothesis on α,β. The hypotheses α≠0, β≠0 are what Corollary B needs after D(Λ−(α,β/2)) = {(0,0),(0,1),(1/2,0),(−α/2,−β)} (so s=1/2, a=−α/2, b=−β). They are not in the paper text, so this is a deliberate reading; it is not a faithful transcription of an explicit statement. Flag this in the ledger (a bonus item). The cases α=0 or β=0 are not covered by the source argument. The conclusion matches the paper's remark. The hypotheses are non-vacuous.
- thmC_isCompact / thmC_measure_zero / thmC_totallyDisconnected: PASS. `Λ₃.card = 3` is exactly "three distinct points". g≠0. Conclusions: IsCompact in ℝ×ℝ; `volume` on ℝ×ℝ is the product Lebesgue measure; `IsTotallyDisconnected` (every preconnected subset is a subsingleton) matches "totally disconnected". Note: totally disconnected is for the subset topology, which is the standard sense.
- thmC_dimH_le_one_of_marstrand: PASS_WITH_NOTES. Conclusion `dimH E ≤ 1` (ENNReal; in the sup metric, equal to the Euclidean value). Hypotheses hBes, hMar are sufficient for the L1730-1747 route (see above). Note: the dependence on hBes/hMar means Theorem C.3 is not unconditional, which is ruled (S-3). It must be stated as such in any final summary.
- thmC_ae_linearIndependent: PASS_WITH_NOTES. The family is indexed by `Fin 4`, not by a Finset subtype. This is the correct "ordered configuration" form. Coincident configurations make the family dependent, but form a null set, matching the source (L289: "ordered four-point configuration"). `volume` on `Fin 4 → ℝ×ℝ` is `Measure.pi` of the product Lebesgue measures. It has the same null sets as Lebesgue on ℝ⁸ (via the measurable equiv), so the meaning is preserved. Note: no hg-free issue; hg is required. This is the consequence of the previous parts and R-5 (Tonelli).

## Semantic hazards examined (none found)
- No division by zero or junk-value appears in these declarations.
- ℝ×ℝ coercions fine; numerals in the Finset literals elaborate as reals (checked).
- `μH`, `dimH`, `volume` on ℝ×ℝ: the sup metric and product measure are standard. Nothing changes meaning, as null sets and Hausdorff dimension are invariant.
- Hypotheses are satisfiable. Examples: Λ₃={0,(1,0),(0,1)}; any g≠0; the Finset literals have distinct points under the stated hypotheses.

## Things noticed outside scope
- dz_prop21 uses `E : Set ℕ` with `∀ k ∈ E, ∀ j ∈ Icc 1 k` and requires `Odd k`; this is ERRATA W-6 territory. Not reviewed here.
- lemma41's final division is real division; denominators are products of norms and could be 0. Then `x/0=0` makes the C₂ ≤ ratio bound false-but-vacuous issue possible. The other reviewer should check that the denominator is nonzero on Pset or that the bound C₂ ≤ … handles it. (With C₂>0 and a zero denominator, the first conjunct is false, so the statement would then be a stronger claim, not weaker.)

## Suggested fixes
1. corCounterexampleConfig: add a docstring note "α,β ≠ 0 are the hypotheses needed for Cor B; not stated in L307-L325", and add a DEVIATIONS/ERRATA entry. No change to the Lean code needed.
2. Optional: add comments to Besicovitch/Marstrand Props naming the references (Besicovitch 1952; Marstrand 1954 / Mattila Thm 10.10) and that the sup-metric is bi-Lipschitz equivalent to the Euclidean one.
3. Optional: add a docstring line to thmC_ae_linearIndependent stating that the volume on `Fin 4 → ℝ × ℝ` is Measure.pi of the Lebesgue measure on ℝ×ℝ, i.e. Lebesgue measure on ℝ⁸ up to null sets.
No FAIL items; no Lean edits required.
