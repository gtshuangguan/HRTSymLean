# Seal audit e47fa16: thm31, corB, corCounterexampleConfig
Verdict: PASS_WITH_NOTES

## Findings
1. Diff: `git diff 5c5c08c e47fa16 -- HRTSym/Frozen/{Thm31,CorB,CorCounterexampleConfig}.lean` changes one line each, `by sorry` -> `by exact HRTSym.Provider.<name> ...`, inside the proof markers. `check_frozen_anchors.py` printed "FROZEN-ANCHOR GUARD OK" (rc 0).
2. Axioms: `#print axioms` for all three gives [propext, Classical.choice, Quot.sound]. The grep for sorry/axiom/native_decide/maxHeartbeats/admit/unsafe/implemented_by/extern/opaque/set_option over Reductions.lean, CounterexampleRed.lean, the 3 providers and the 3 frozen files found no matches (rc 1). `lake env leanchecker HRTSym.Frozen.{Thm31,CorB,CorCounterexampleConfig}` exits 0 for each.
3. Statements.
   - thm31 is the paper's Theorem 3.1 specialised to F={-1,0,1}, b1=b, b2=-b with a*b≠0. The paper's L265-L268 treats this symmetric case as the n=1 instance. It is a deliberate specialisation (route R-1), not the general theorem. The general statement is Theorem A.
   - corB matches Corollary B. The hypothesis a*b*s≠0 implies the four points are distinct, so the paper's distinctness condition is automatic.
   - Real-valuedness `∀ᵐ t, (g t).im = 0` is correct for g in L2. Lp elements are a.e. classes, so a.e. is the right quantifier. It is the hypothesis the proof uses (star g = g).
   - D-2 (α,β≠0) is a fair reading. The paper does not print the condition. After the dilation the Corollary B point is (-α/2, -β) with s = 1/2, so Corollary B needs α≠0 and β≠0. The cases α=0 or β=0 give a collinear triple or a different configuration that Corollary B does not cover. The paper's claim there is unproved by its own argument, so excluding them is honest. Note: the frozen corollary is weaker than the paper's wording for α·β=0, and this is documented in D-2.
4. Route conformance.
   - R-1: `thm31_of_thmA` takes Theorem A as a hypothesis, with F={-1,0,1}, b₁=b, b₂=-b. It proves the finset equality by ext and transports along `Finset.equivOfEq`. It uses no Okoudjou–Pfander.
   - R-6: `corB_of_thm31` takes thm31 as a hypothesis. Its Provider applies it to `HRTSym.thm31`, so there is no circularity (Provider.CorB imports Frozen.Thm31 only). Proof logic, case by case on coefficient c2 of T_s g:
     - c2=0: the relation lives on the five-point set with d2=d4=0, and thm31 gives all coefficients 0. Covered.
     - c2≠0: solve T_s g = x0·g + x1·π(0,1)g + x3·π(a,b)g. Conjugate using star g = g and star π(z)f = π(z1,-z2)(star f). Subtract to get a five-point relation with coefficients (x0-x̄0, x1, -x̄1, x3, -x̄3). thm31 gives x1=0 and x3=0. Then T_s g = x0·g, and `w7_translation_eigen_false` (s≠0, ‖c‖=1, dominated convergence with weight 1/(1+|x|)) gives g=0, a contradiction. Covered.
     - All four coefficients are handled and the Finset-subtype/Fin 4 bijection is proved. No three-point HRT and no Okoudjou–Pfander are used. Honest and complete.
   - Counterexample: `corCounterexampleConfig_of_corB` translates by ν=(-α,-β/2) and dilates by A(x,y)=(x/2,2y). The target set is proved equal to {(0,0),(0,1),(1/2,0),(-α/2,-β)} (`hfin`). `dilation_preserves_real` preserves real-valuedness. The covariance has unit coefficients, A is injective, and the translation lemma `linearIndependent_tfShift_translate` is used. Matches paper L318-L325. Corollary B is applied with s=1/2, a=-α/2, b=-β.
5. Notes (non-blocking):
   - thm31 is only the symmetric n=1 case, as chosen (R-1).
   - D-2 excludes α·β=0 relative to the paper's unqualified wording.
   - The Infra files import ThmA only via the providers (Reductions takes hypotheses). thm31's axioms are standard because ThmA is sealed in the same commit.

## Commands
- `git diff 5c5c08c e47fa16 -- <3 frozen files>`: 3 one-line sorry->exact changes.
- `python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json`: FROZEN-ANCHOR GUARD OK, rc=0.
- `tools/lean-gate.sh check /tmp/audit-red/ax.lean`: three standard-axiom lines as above.
- `lake env leanchecker HRTSym.Frozen.Thm31 / CorB / CorCounterexampleConfig`: rc=0 each, no output.
- grep (patterns above): no matches.
