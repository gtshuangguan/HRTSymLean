module

public import Mathlib
public import HRTSym.Infra.DZ.Continuants
public import HRTSym.Infra.DZ.Elementary

public section
noncomputable section
namespace HRTSym

theorem dz_convergent_ineq6 (α : ℝ) (hα : Irrational α) (k n : ℕ)
    (hn : n ≤ (α.convergent k).den) :
    |(n : ℝ) * α - (n : ℝ) * (α.convergent k).num /
      (α.convergent k).den| ≤ 1 / ((α.convergent k).den : ℝ) := by
  apply dz_ineq6 α ((α.convergent k).num : ℝ) (α.convergent k).den
    (α.convergent (k + 1)).den n (α.convergent k).pos
    (dz_convergent_den_mono α hα k) hn
  simpa only [Rat.cast_def] using dz_convergent_approx α hα k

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
