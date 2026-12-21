import re, os, json, hashlib, pathlib
src = open('/tmp/p1/Phase1Draft.lean').read()
root = pathlib.Path('/home/user/hrtsymlean')
# extract blocks: docstring + declaration until next blank-line-separated "/--" or "/-!" or "end HRTSym"
body = src.split('namespace HRTSym',1)[1].rsplit('end HRTSym',1)[0]
chunks = re.split(r'\n(?=/--|/-! )', body)
decls = {}
for c in chunks:
    c = c.strip('\n')
    m = re.search(r'^(?:abbrev|def|theorem)\s+(\S+)', c, re.M)
    if not m or c.startswith('/-! '): continue
    decls[m.group(1)] = c.rstrip() + '\n'
e_full = decls['e']
i = e_full.index('\ntheorem norm_e')
decls['e'] = e_full[:i].rstrip()+'\n'
lemmas = e_full[i:].strip()+'\n'
print(list(decls))
DEFS = {  # name: (module, deps(def modules), infra imports, source range, contract)
 'L2R': ('L2R', [], [], '174-178', 'paper.def.L2'),
 'e': ('E', [], [], '470-475', 'paper.def.e'),
 'translation': ('Translation', ['L2R'], [], '175-176', 'paper.def.T'),
 'modulation': ('Modulation', ['L2R','E'], ['HRTSym.Infra.EBasic'], '175-176', 'paper.def.M'),
 'tfShift': ('TfShift', ['Translation','Modulation'], [], '175-182,1595', 'paper.def.pi'),
 'extensionFailureSet': ('ExtensionFailureSet', ['TfShift'], [], '1604-1613', 'paper.def.E'),
 'distInt': ('DistInt', [], [], '470-472', 'paper.def.distInt'),
 'BesicovitchCompactSubsets': ('BesicovitchCompactSubsets', [], [], '1734-1737', 'ext.besicovitch'),
 'MarstrandSlicing': ('MarstrandSlicing', [], [], '1738-1741', 'ext.marstrand'),
}
THMS = {
 'thmA': ('ThmA', ['TfShift'], '234-244', 'paper.thmA'),
 'thm31': ('Thm31', ['TfShift'], '847-850', 'paper.thm31'),
 'corB': ('CorB', ['TfShift'], '289-297', 'paper.corB'),
 'corCounterexampleConfig': ('CorCounterexampleConfig', ['TfShift'], '307-325', 'paper.cor.counterexampleConfig'),
 'thmC_isCompact': ('ThmCIsCompact', ['ExtensionFailureSet'], '338-347', 'paper.thmC.compact'),
 'thmC_measure_zero': ('ThmCMeasureZero', ['ExtensionFailureSet'], '338-347', 'paper.thmC.null'),
 'thmC_dimH_le_one_of_marstrand': ('ThmCDimH', ['ExtensionFailureSet','BesicovitchCompactSubsets','MarstrandSlicing'], '338-347', 'paper.thmC.dimH'),
 'thmC_totallyDisconnected': ('ThmCTotallyDisconnected', ['ExtensionFailureSet'], '338-347', 'paper.thmC.totallyDisconnected'),
 'thmC_ae_linearIndependent': ('ThmCAeLinearIndependent', ['TfShift'], '338-347', 'paper.thmC.aeIndependent'),
 'dz_prop21': ('DZProp21', ['E','DistInt'], '501-505', 'dz.prop21'),
 'lemma41': ('Lemma41', ['E'], '1253-1270', 'paper.lemma41'),
}
HEAD = """module

public import Mathlib
{imports}
/-!
# {title}

Frozen {kind} anchor (see `manifest/frozen-anchors.json`). {note}
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

"""
THEAD = HEAD.replace('@[expose] public section','public section')
TAIL = "\nend HRTSym\n\nend\n\nend\n"
def write(p, t):
    p = root/p; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(t)
# infra helper for modulation
infra = """module

public import Mathlib
public import HRTSym.Frozen.Defs.L2R
public import HRTSym.Frozen.Defs.E

/-!
# Basic facts about `e(x) = e^{2πix}`

Infrastructure used by the body of `HRTSym.modulation`. Not a frozen anchor.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

""" + lemmas + TAIL
write('HRTSym/Infra/EBasic.lean', infra)
for n,(mod,deps,inf,rng,con) in DEFS.items():
    imps = "\n".join(f"public import HRTSym.Frozen.Defs.{d}" for d in deps) + ("\n" if deps else "")
    imps += "".join(f"public import {i}\n" for i in inf)
    write(f'HRTSym/Frozen/Defs/{mod}.lean', HEAD.format(imports=imps, title=n, kind='definition', note='Do not edit.') + decls[n] + TAIL)
for n,(mod,deps,rng,con) in THMS.items():
    imps = "\n".join(f"public import HRTSym.Frozen.Defs.{d}" for d in deps) + f"\nimport HRTSym.Provider.{mod}\n"
    d = decls[n]
    sig, _ = d.rsplit(':= by\n  sorry',1)
    text = "-- FROZEN_ANCHOR_PREFIX_BEGIN\n" + THEAD.format(imports=imps, title=n, kind='theorem', note='Only the proof body\nbetween the proof markers may change, and only to `by exact <provider export>`.') + sig + ":=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n-- FROZEN_ANCHOR_PROOF_END\n-- FROZEN_ANCHOR_SUFFIX_BEGIN\n" + TAIL + "-- FROZEN_ANCHOR_SUFFIX_END\n"
    write(f'HRTSym/Frozen/{mod}.lean', text)
    prov = f"""module

public import Mathlib
{chr(10).join(f"public import HRTSym.Frozen.Defs.{x}" for x in deps)}

/-!
# Provider for `HRTSym.{n}`

Proof of the frozen anchor `HRTSym/Frozen/{mod}.lean`, to be exported as
`HRTSym.Provider.{n}`. Quarantined while the anchor is DRAFT_SORRY.
-/

public section

noncomputable section

namespace HRTSym.Provider

end HRTSym.Provider

end

end
"""
    write(f'HRTSym/Provider/{mod}.lean', prov)
json.dump({'DEFS':DEFS,'THMS':THMS}, open('/tmp/gen/meta.json','w'))
