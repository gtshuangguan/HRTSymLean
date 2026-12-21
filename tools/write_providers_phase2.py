"""Write provider modules and seal bodies for the theorem anchors closed on 2026-12-21."""
import re, json
SPEC = {
 'ThmA': ('thmA', 'F hF a ha b₁ b₂ hb g hg',
   ['HRTSym.Infra.ThmANormalize','HRTSym.Infra.ThmARat','HRTSym.Infra.ThmAIrr3'], [],
   'HRTSym.thmA_of_relNoSol (HRTSym.relNoSol_of_parts HRTSym.relNoSol_irrational) F hF a ha b₁ b₂ hb g hg'),
 'Thm31': ('thm31', 'a b hab g hg', ['HRTSym.Infra.Reductions'], ['HRTSym.Frozen.ThmA'],
   'HRTSym.thm31_of_thmA HRTSym.thmA a b hab g hg'),
 'CorB': ('corB', 'g hg hreal s a b habs', ['HRTSym.Infra.Reductions'], ['HRTSym.Frozen.Thm31'],
   'HRTSym.corB_of_thm31 HRTSym.thm31 g hg hreal s a b habs'),
 'CorCounterexampleConfig': ('corCounterexampleConfig', 'α β hα hβ g hg hreal', ['HRTSym.Infra.CounterexampleRed'], ['HRTSym.Frozen.CorB'],
   'HRTSym.corCounterexampleConfig_of_corB HRTSym.corB α β hα hβ g hg hreal'),
 'ThmCMeasureZero': ('thmC_measure_zero', 'g hg Λ₃ hΛ', ['HRTSym.Infra.LineSets','HRTSym.Infra.EConstraints'], ['HRTSym.Frozen.ThmA','HRTSym.Frozen.ThmCIsCompact'],
   'HRTSym.measure_zero_of_C1 (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1'),
 'ThmCDimH': ('thmC_dimH_le_one_of_marstrand', 'hBes hMar g hg Λ₃ hΛ', ['HRTSym.Infra.LineSets','HRTSym.Infra.EConstraints'], ['HRTSym.Frozen.ThmA','HRTSym.Frozen.ThmCIsCompact'],
   'HRTSym.dimH_le_one_of_C1 hBes hMar (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1'),
 'ThmCTotallyDisconnected': ('thmC_totallyDisconnected', 'g hg Λ₃ hΛ', ['HRTSym.Infra.LineSets','HRTSym.Infra.EConstraints'], ['HRTSym.Frozen.ThmA','HRTSym.Frozen.ThmCIsCompact'],
   'HRTSym.isTotallyDisconnected_of_C1_C2 (HRTSym.thmC_isCompact g hg Λ₃ hΛ) (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).1 (HRTSym.eConstraints_of_thmA HRTSym.thmA g hg Λ₃ hΛ).2'),
 'ThmCAeLinearIndependent': ('thmC_ae_linearIndependent', 'g hg', ['HRTSym.Infra.AeIndep'], ['HRTSym.Frozen.ThmCMeasureZero'],
   'HRTSym.thmC_ae_linearIndependent_of_measure_zero HRTSym.thmC_measure_zero g hg'),
}
for mod,(name,binders,pub,priv,body) in SPEC.items():
    fz=open(f'HRTSym/Frozen/{mod}.lean').read()
    hdr_imports=[l for l in fz.split('\n') if l.startswith('public import')]
    i=fz.index(f'theorem {name} '); j=fz.index(':=\n-- FROZEN_ANCHOR_PROOF_BEGIN',i)
    stmt=fz[i:j]
    imps='\n'.join(hdr_imports+[f'public import {m}' for m in pub]+[f'import {m}' for m in priv])
    prov=f'''module

{imps}

/-!
# Provider for `HRTSym.{name}`

Proof of the frozen anchor `HRTSym/Frozen/{mod}.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

{stmt}:=
  {body}

end HRTSym.Provider

end

end
'''
    open(f'HRTSym/Provider/{mod}.lean','w').write(prov)
    new=fz.replace("-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n",f"-- FROZEN_ANCHOR_PROOF_BEGIN\n  by exact HRTSym.Provider.{name} {binders}\n")
    assert new!=fz, mod
    open(f'HRTSym/Frozen/{mod}.lean','w').write(new)
t=open('manifest/frozen-anchors.json').read()
for mod in SPEC:
    i=t.index(f'"id": "{mod}_v1"'); j=t.index('"state": "DRAFT_SORRY"',i)
    assert j-i<6000, mod
    t=t[:j]+'"state": "SEALED"'+t[j+len('"state": "DRAFT_SORRY"'):]
open('manifest/frozen-anchors.json','w').write(t)
print('ok')
