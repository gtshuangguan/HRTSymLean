module

public import Mathlib
public import HRTSym.Infra.DZ.Continuants
public import HRTSym.Infra.DZ.Elementary

public section
noncomputable section
namespace HRTSym

/-- For odd k this is the Bezout identity giving p inverse = N_(k-1) modulo N. -/
theorem dz_odd_bezout (α : ℝ) (hα : Irrational α) (k : ℕ) (hk : Odd k) :
    (α.convergent k).num * ((α.convergent (k - 1)).den : ℤ) -
      (α.convergent (k - 1)).num * ((α.convergent k).den : ℤ) = 1 := by
  have hk0 : 1 ≤ k := by obtain ⟨m, hm⟩ := hk; omega
  have hh := dz_convergent_determinant α hα (k - 1)
  rw [Nat.sub_add_cancel hk0, hk.neg_one_pow] at hh
  linarith

end HRTSym
end
end
