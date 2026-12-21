module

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

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem memLp_e_mul (b : ℝ) (f : L2R) : MemLp (fun t => e (b * t) * f t) 2 volume :=
  (Lp.memLp f).of_le
    ((continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simp [norm_e])

end HRTSym

end

end
