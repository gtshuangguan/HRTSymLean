# HRTSymLean: rules for prover agents (Codex workers)

Lean 4.37.1 + Mathlib v4.37.1 (module system). Repository root: /home/user/hrtsymlean.

## Hard rules (verbatim, non-negotiable)
- Edit ONLY the files your packet says you own. Create new files only at the paths your packet names. Never edit anything under HRTSym/Frozen/, manifest/, graph/, docs/, source/, scripts/, tools/, lakefile.toml, lake-manifest.json, HRTSym.lean.
- Run NO git commands. Do not delete or move other files.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option maxHeartbeats`, `@[implemented_by]`, `unsafe`, `opaque` placeholders, or new `def ... : Prop` that packages a theorem's conclusion. No hypothesis that assumes what is to be proved; an input of the wrong form is a lemma to prove.
- Never import a module under HRTSym/Frozen/ other than HRTSym/Frozen/Defs/* (theorem anchors are quarantined DRAFT_SORRY), and never import another packet's Provider module.
- Every .lean file is a module: first line `module`, then `public import Mathlib` / `public import HRTSym...` for everything the public statements mention, then `public section` ... `end`. Use namespace `HRTSym` (Infra) or `HRTSym.Provider` (providers). Prefix helper lemma names with your packet tag to avoid clashes unless the packet gives exact names.
- Files at most 1500 lines; split into several modules if larger.
- Compile ONLY through the gate (it limits concurrent Lean jobs; waiting is normal, not a hang):
    tools/lean-gate.sh check HRTSym/Infra/YourFile.lean          # elaborate one file
    tools/lean-gate.sh build HRTSym.Infra.YourFile              # build a module so others can import it
  Before a file can import another new module, build that module with the gate. Never run bare `lake build` of the whole project, never `lake update`, never `lake clean`.
- Search Mathlib with grep/rg under .lake/packages/mathlib/Mathlib (fast) before proving something by hand.
- Do not stop early. Stop only when all targets are proved and the file(s) compile with no errors and no `sorry` warnings, or when you can exhibit that a target is false/unprovable as stated (give the counterexample or missing hypothesis), or at your time budget.

## Handoff (write to the HANDOFF path in your packet)
Files created; exact final statements; approach; the exact check commands you ran and their result; `#print axioms` output for each main result (run in a scratch file under /tmp, through the gate); remaining uncertainty.
