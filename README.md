# The HRT conjecture for symmetric configurations, formalized in Lean 4

A complete, machine-checked proof of the main theorems of

> S. Guan and K. A. Okoudjou, *The HRT Conjecture for Symmetric Configurations and
> Real-Valued Functions*, https://arxiv.org/abs/2607.26878

(the version formalized is v2, pinned as
[source/arxiv-2607.26878v2-Revision.tex](source/arxiv-2607.26878v2-Revision.tex) with its hash
in [source/SHA256SUMS](source/SHA256SUMS)), together with Proposition 2.1 of Demeter and
Zaharescu (J. Math. Anal. Appl. 2012), on which the paper relies.

For $\lambda = (a,b) \in \mathbb R^2$ the time-frequency shift $\pi(\lambda) = M_b T_a$ acts on
$g \in L^2(\mathbb R)$ by $\pi(\lambda) g(t) = e^{2\pi i b t} g(t-a)$, and for a finite
$\Lambda \subset \mathbb R^2$ the Gabor system is
$\mathcal G(g,\Lambda) = \lbrace \pi(\lambda) g : \lambda \in \Lambda \rbrace$. The
Heil–Ramanathan–Topiwala (HRT) conjecture asked whether $\mathcal G(g,\Lambda)$ is always
linearly independent for $g \ne 0$. The paper proves independence for finitely many
commensurably spaced points on a line plus two points on a parallel line, for a class of
four-point configurations with real-valued windows, and describes the set of dependent
extensions of a three-point system,

$$\mathcal E(g,\Lambda_3) = \lbrace \lambda \in \mathbb R^2 : \pi(\lambda) g \in
\operatorname{span} \mathcal G(g,\Lambda_3) \rbrace .$$

The formalization is written in Lean 4 on top of Mathlib. It contains no `sorry` and uses no
axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), for the whole
import closure of every public statement.

## The main theorems

Each statement is a frozen declaration in [HRTSym/Frozen](HRTSym/Frozen), one per file, in the
namespace `HRTSym`; [HRTSym.lean](HRTSym.lean) imports the whole library. Throughout,
$g \in L^2(\mathbb R)$ is `g : L2R` with $g \ne 0$, and linear independence is Mathlib's
`LinearIndependent ℂ` of the family indexed by the points of the configuration.

**Theorem A** (two parallel lines with commensurable spacings), `HRTSym.thmA` in
[ThmA.lean](HRTSym/Frozen/ThmA.lean). For every finite nonempty $F \subset \mathbb Z$, $a \ne 0$
and $b_1 \ne b_2$, the system $\mathcal G(g,\Lambda)$ with
$\Lambda = \lbrace (0,k) : k \in F \rbrace \cup \lbrace (a,b_1),(a,b_2) \rbrace$ is linearly
independent.

**Theorem 3.1** (symmetric (3,2) configurations), `HRTSym.thm31` in
[Thm31.lean](HRTSym/Frozen/Thm31.lean). If $ab \ne 0$, then
$\mathcal G(g, \lbrace (0,0),(0,\pm 1),(a,\pm b) \rbrace)$ is linearly independent.

**Corollary B** (real-valued four-point systems), `HRTSym.corB` in
[CorB.lean](HRTSym/Frozen/CorB.lean). If $g$ is real-valued almost everywhere and
$abs \ne 0$, then $\mathcal G(g, \lbrace (0,0),(0,1),(s,0),(a,b) \rbrace)$ is linearly
independent.

**The $\Lambda_{\alpha,\beta}$ corollary** (paper L307–L325), `HRTSym.corCounterexampleConfig`
in [CorCounterexampleConfig.lean](HRTSym/Frozen/CorCounterexampleConfig.lean). If $g$ is
real-valued and $\alpha, \beta \ne 0$, then $\mathcal G(g,\Lambda_{\alpha,\beta})$ with
$\Lambda_{\alpha,\beta} = \lbrace (0,0),(\alpha,\beta/2),(\alpha+1,\beta/2),(\alpha,(\beta+1)/2)
\rbrace$ is linearly independent. These are the configurations of the recent counterexamples
to HRT, which use complex-valued windows.

**Theorem C** (structure of dependent extensions), in five parts. Let $\Lambda_3$ have three
points.

1. `HRTSym.thmC_isCompact` ([ThmCIsCompact.lean](HRTSym/Frozen/ThmCIsCompact.lean)):
   $\mathcal E(g,\Lambda_3)$ is compact.
2. `HRTSym.thmC_measure_zero` ([ThmCMeasureZero.lean](HRTSym/Frozen/ThmCMeasureZero.lean)):
   it has Lebesgue measure zero.
3. `HRTSym.thmC_dimH_le_one_of_marstrand` ([ThmCDimH.lean](HRTSym/Frozen/ThmCDimH.lean)): it
   has Hausdorff dimension at most one, assuming Besicovitch's subset theorem and Marstrand's
   slicing theorem (taken as hypotheses, see below).
4. `HRTSym.thmC_totallyDisconnected`
   ([ThmCTotallyDisconnected.lean](HRTSym/Frozen/ThmCTotallyDisconnected.lean)): it is totally
   disconnected.
5. `HRTSym.thmC_ae_linearIndependent`
   ([ThmCAeLinearIndependent.lean](HRTSym/Frozen/ThmCAeLinearIndependent.lean)): for almost
   every $\mu \in (\mathbb R^2)^4$ (product Lebesgue measure), $\mathcal G(g, \lbrace \mu_1,
   \dots, \mu_4 \rbrace)$ is linearly independent.

**Lemma 4.1** (product estimates for Laurent polynomials), `HRTSym.lemma41` in
[Lemma41.lean](HRTSym/Frozen/Lemma41.lean), and **Demeter–Zaharescu Proposition 2.1**,
`HRTSym.dz_prop21` in [DZProp21.lean](HRTSym/Frozen/DZProp21.lean), are frozen and proved as
well, since the paper's arguments rest on them.

### Definitions

The frozen definitions are in [HRTSym/Frozen/Defs](HRTSym/Frozen/Defs):
`L2R := Lp ℂ 2 (volume : Measure ℝ)`; `e x := exp(2πix)`; `translation a` (composition with
$t \mapsto t - a$); `modulation b` (multiplication by $e(bt)$); `tfShift (a,b) :=
modulation b ∘ translation a`; `extensionFailureSet g Λ₃` for $\mathcal E(g,\Lambda_3)$;
`distInt x := |x − round x|`; and the two Props `BesicovitchCompactSubsets` and
`MarstrandSlicing`, stated on $\mathbb R \times \mathbb R$ with the sup metric.

## Scope and differences from the paper

The rulings are recorded in [docs/DEVIATIONS.md](docs/DEVIATIONS.md), each approved by the
author (S. Guan). The ones a reader should know:

- **Theorem C.3 is conditional** on Besicovitch's subset theorem and Marstrand's slicing
  theorem, which are not in Mathlib (S-3). The statement takes them as hypotheses.
- **The $\Lambda_{\alpha,\beta}$ corollary assumes $\alpha, \beta \ne 0$** (D-2). The paper's
  argument goes through Corollary B with $s = 1/2$, $a = -\alpha/2$, $b = -\beta$, which needs
  exactly this.
- **Theorem C is split** into the five statements above (S-2).
- **Proof routes R-1 to R-7** replace cited results by arguments proved here. None of the proofs
  uses Linnell's theorem, three-point HRT, the Okoudjou–Pfander extension results, DZ Theorem 1.4
  or the collinear case of Heil–Ramanathan–Topiwala. The only results imported from outside Lean
  and Mathlib are the two hypotheses of C.3.
- **DZ Proposition 2.1 is proved, not assumed** (S-4). Its printed proof has gaps (the choice of
  scales, the small-$N$ range, residue-class harmonic sums); the Lean proof closes them.

The out-of-scope items are the remarks in the introduction and DZ Corollary 2.3 (S-1). Findings
about the paper's text are in [docs/ERRATA.md](docs/ERRATA.md).

## Repository layout

- [HRTSym/Frozen](HRTSym/Frozen): the 20 frozen declarations (9 definitions, 11 theorems). A
  theorem's body is only `by exact HRTSym.Provider.<name> …`.
- [HRTSym/Provider](HRTSym/Provider): one proof per frozen theorem.
- [HRTSym/Infra](HRTSym/Infra): the supporting library — time-frequency shift API, unitary
  covariances (dilation, reflection, chirp, $L^2$ Fourier transform), exponential polynomials,
  continued fractions, the DZ proof ([Infra/DZ](HRTSym/Infra/DZ)), Riemann sums, Theorem A by
  cases, planar line-set geometry, and the reductions between the theorems.
- [manifest/frozen-anchors.json](manifest/frozen-anchors.json): hashes and states of the frozen
  declarations.
- [graph](graph): the source dependency graph of the paper, with Lean status per node.
- [docs](docs): rulings, findings, status ([docs/STATUS.md](docs/STATUS.md)), approval records
  and audits.
- [scripts](scripts): the guard scripts. [source](source): the pinned paper and DZ.

## How the statements are checked

- **Frozen statements.** Each public declaration was drafted from the pinned source, checked by
  two independent statement reviews, approved by the author and frozen. The manifest records a
  hash of the frozen text, checked by `check_frozen_anchors.py`, and a hash of each elaborated
  statement (`abi_sha256`), recomputed by `compute_abi.py`.
- **Seal audits.** After each proof, an independent refute-first audit checked the statement,
  the proof's import closure and its axioms. The records are in [docs/audits](docs/audits).
- **Trust base.** `check_trust_base.py` scans `HRTSym/` for `native_decide`, `implemented_by`,
  `@[extern]`, `unsafe`, `debug.` options and reduction axioms; walks the constant closure of
  every frozen declaration and fails on any axiom other than the standard three; and with
  `--replay` rechecks in Lean's kernel, with `leanchecker`, each of the 85 project modules that
  supplies a constant.
- **Dependency graph.** [graph/DEPGRAPH.md](graph/DEPGRAPH.md) maps the paper's results to
  their dependencies, the approved proof routes and the Lean declarations. It passed an
  independent slice and global review, and the route amendments were independently reviewed.

## Building and checking

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
lake exe cache get   # download the Mathlib build cache
lake build           # build the library
```

The toolchain is `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`. To print the axioms of the
main theorems:

```sh
cat > /tmp/Axioms.lean <<'EOF'
import HRTSym
#print axioms HRTSym.thmA
#print axioms HRTSym.thm31
#print axioms HRTSym.corB
#print axioms HRTSym.corCounterexampleConfig
#print axioms HRTSym.thmC_isCompact
#print axioms HRTSym.thmC_measure_zero
#print axioms HRTSym.thmC_dimH_le_one_of_marstrand
#print axioms HRTSym.thmC_totallyDisconnected
#print axioms HRTSym.thmC_ae_linearIndependent
#print axioms HRTSym.lemma41
#print axioms HRTSym.dz_prop21
EOF
lake env lean /tmp/Axioms.lean
```

Each line reports `[propext, Classical.choice, Quot.sound]`. The guards:

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json
python3 scripts/check_lean_modules.py --root .
python3 scripts/check_duplicate_names.py --root .
python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --manifest graph/DEPGRAPH_COVERAGE.md \
  --source-root . --require-complete-coverage --require-all-reachable --check
python3 scripts/compute_abi.py manifest/frozen-anchors.json   # compare with abi_sha256
python3 scripts/check_trust_base.py --replay                  # kernel replay, about 15 minutes
```

## How this formalization was made

The project was orchestrated by Claude Opus 5.5 under the supervision of Shuang Guan, who
approved every frozen statement, every ruling on how to read the paper, and every proof route
that departs from the printed argument. Most first drafts of the proofs were written by
OpenAI GPT 6 Luna and GPT 6.1 Sol workers through the Codex CLI, and Claude Sonnet workers
finished the rest. The statement reviews, seal audits and graph reviews were done by independent
Claude Sonnet reviewers, separate from the agents that wrote the proofs. The work followed the
frozen-anchor workflow of Scott Armstrong's
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
and took one day (21 December 2026). The status of every declaration, with its rulings and
audit records, is in [docs/STATUS.md](docs/STATUS.md).

## Authors and citation

The paper is by Shuang Guan and Kasso A. Okoudjou. If you use this formalization, please cite
the paper.

## Acknowledgements

Built on Lean 4, Mathlib and Lake. The guard scripts and the workflow come from Scott Armstrong's
LeanAutoformalizationSkills. Some infrastructure (STFT decay, Fourier covariance) was adapted
from the authors' earlier formalization of *Linear Dependence of Time-Frequency Shifts:
Counting, Stability, and Geometry*.

## License

No license has been chosen yet for the project's own code. The scripts from
LeanAutoformalizationSkills are CC BY 4.0 (see
[scripts/THIRD_PARTY_NOTICES.md](scripts/THIRD_PARTY_NOTICES.md)).
