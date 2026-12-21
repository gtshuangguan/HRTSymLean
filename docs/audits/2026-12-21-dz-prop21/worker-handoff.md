# S1 handoff — COMPLETE: HRTSym.Provider.dz_prop21 proved

## Status
`HRTSym.Provider.dz_prop21` (HRTSym/Provider/DZProp21.lean) is proved, no sorry/axiom. Statement text is byte-identical to the frozen `HRTSym.dz_prop21` binders (checked by a diff script).
`#print axioms HRTSym.Provider.dz_prop21` → `[propext, Classical.choice, Quot.sound]` (scratch file /tmp/s1s/ax.lean, run through tools/lean-gate.sh check).
Build: `tools/lean-gate.sh build HRTSym.Provider.DZProp21` → success, no sorry warnings.
Provider imports: Mathlib, HRTSym.Frozen.Defs.{E,DistInt}, and HRTSym.Infra.DZ.{Assembly,ReversalCF,PhaseApprox,Convergent,Multiscale} only.

## New files this run (HRTSym/Infra/DZ/)
- Reversal.lean: integer step matrices `dzPm`, products `dzR`, transpose-reversal `dzR_reverse`, determinant/cross identities, monotone/2-step/growth bounds, alternating-series approximation `dzR_approx` (|c_m/M_m - c_l/M_l| ≤ 1/(M_l M_{l+1})), `dzR_coprime`, `dz_reverse_ends` (M_k=N_k, c_k=N_{k-1}).
- ReversalCF.lean: `dzQuot` (partial quotients from denominators), `dz_reversed_data` (the reversed CF N_k/N_{k-1}=[a_k;…,a_1] data: q,c with all growth/approx/coprime facts; a_i ≤ D·M for i≥2 via ScaleBridge, a_1 handled with constant (α.convergent 1).den). This closes the "CF reversal", l0 base case and α-dependent a₁ constant gaps.
- Multiscale.lean: `dzL` (cutoff ⌈x^{3/2}⌉), `dz_block_bound`, `dz_block_partition`, `dz_sym_harmonic`, `dz_fract_sum_harm`, `dz_multiscale` — the DZ (11) estimate with explicit K(C): |Σ_{1≤|j|≤P} {u+βj}/j| ≤ K μ for all P<N=q_k. Uses ONLY the first scale l1 (first l with q_l ≥ μ⁴), small-j harmonic bound via log, per-block replacement + signed residue annulus, geometric sums; no l0 needed (the l0 step of DZ is unnecessary since P<N). Closes l1 dichotomy / ±j pairing / M^{15/2} gaps.
- ScaledError.lean (previously broken, fixed final calc: it did not compile).
- Perm.lean: `dzNOf`, `dzJrep` (n ↦ nearest rep of np mod N to Nx), inverse relations, `dz_weight` (n/N = fract(qJ/N)+[N|qJ]).
- Setup.lean: distInt periodicity, `dz_grid_sep_perm` (grid separation transfers along n↦np mod N).
- Phase.lean: `dzh`, `dzz`, per-factor ratio identity `dz_ratio_eq`, bound `dz_z_bound`.
- Reindex.lean: offsets `dzj`, `dz_reindex` (n-sum over middle range = j-sum), injectivity.
- APart.lean: `dz_z_offset`, `dz_sq_sum`, `dz_taylor_term`, `dz_tail_fract`, `dz_mult_card`, `dz_main_sum`, `dz_A_sum` (Σ over middle indices of z_n is O(1), reducing to dz_multiscale hypothesis).
- Assembly.lean: `dz_near_part` (≤201 near indices, B=101), `dz_far_part`, `dz_mid_part`, `dz_assembly` (explicit constants, three-way index partition by |j_n|≤100, 100<|j_n|≤N/10, rest).
- HRTSym/Provider/DZProp21.lean: final theorem.

## Notes / corrections to the printed proof
- No separate 100<N<200 or N≤200 case needed: the near set is parametrized by offset |j_n|≤100 (≤201 indices by injectivity of n↦J_n), valid for every N>100. Elementary.lean `dz_small_N` is now unused.
- The far/mid split is by offset j_n=J_n−round(Nx); classes: near (|j|≤100), mid (100<|j|≤⌊N/10⌋), far (rest). Far ratio perturbation ≤18/N each, total ≤18.
- Constants depend only on α (through C=max(1,D+N_1+1)), D, δ.
- Sum of squares uses ∑' 1/j² (Summable) — constant T0 is not evaluated.
- Existing Elementary/Grid/Benchmark etc. reused as before.

## Check commands run
tools/lean-gate.sh build HRTSym.Infra.DZ.Reversal HRTSym.Infra.DZ.ReversalCF HRTSym.Infra.DZ.Multiscale HRTSym.Infra.DZ.Perm HRTSym.Infra.DZ.Setup HRTSym.Infra.DZ.Phase HRTSym.Infra.DZ.Reindex HRTSym.Infra.DZ.APart HRTSym.Infra.DZ.Assembly HRTSym.Provider.DZProp21 — all success.
tools/lean-gate.sh check /tmp/s1s/ax.lean — axioms standard.

## Remaining
Nothing for S1. Frozen anchor body can now be `by exact HRTSym.Provider.dz_prop21 α hα hα0 hα1 E D hE δ hδ0 hδ1` (coordinator task; I did not touch Frozen).
