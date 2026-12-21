module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.ThmANormalize
public import HRTSym.Infra.ThmARat
public import HRTSym.Infra.ThmAIrr3

/-!
# Provider for `HRTSym.thmA`

Proof of the frozen anchor `HRTSym/Frozen/ThmA.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thmA (F : Finset ℤ) (hF : F.Nonempty) (a : ℝ) (ha : a ≠ 0) (b₁ b₂ : ℝ)
    (hb : b₁ ≠ b₂) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥(F.image (fun k : ℤ => ((0 : ℝ), (k : ℝ))) ∪ {(a, b₁), (a, b₂)}) =>
        tfShift (z : ℝ × ℝ) g) :=
  HRTSym.thmA_of_relNoSol (HRTSym.relNoSol_of_parts HRTSym.relNoSol_irrational) F hF a ha b₁ b₂ hb g hg

end HRTSym.Provider

end

end
