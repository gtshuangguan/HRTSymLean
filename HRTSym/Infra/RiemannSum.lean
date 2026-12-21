module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.EBasic

public section

noncomputable section

namespace HRTSym

/-- A pointwise derivative bound gives the corresponding global Lipschitz estimate. -/
theorem w5_lipschitz_of_deriv_bound {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hL : ∀ x, |deriv φ x| ≤ L) (x y : ℝ) :
    |φ y - φ x| ≤ L * |y - x| := by
  have hb : ∀ z ∈ (Set.univ : Set ℝ), ‖fderiv ℝ φ z‖ ≤ L := by
    intro z hz
    rw [← norm_deriv_eq_norm_fderiv]
    simpa [Real.norm_eq_abs] using hL z
  have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (f := φ) (x := x) (y := y) (fun z hz => hφ z) hb (by simp) (by simp)
  simpa [Real.norm_eq_abs] using hh

/-- Replacing `a` by its rational approximation changes the sum by at most `L`. -/
theorem w5_riemann_perturb_sum {φ : ℝ → ℝ} {L a : ℝ} {p : ℤ} {N : ℕ}
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hL : ∀ x, |deriv φ x| ≤ L)
    (hN : 1 ≤ N)
    (ha : |a - (p : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) ^ 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    |(∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) -
      ∑ n ∈ Finset.Icc 1 N,
        φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))| ≤ L := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hterm (n : ℕ) :
      |φ (a * (t + σ * (n : ℝ))) -
        φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))|
        ≤ L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ)) := by
    calc
      _ ≤ L * |a * (t + σ * (n : ℝ)) -
          (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))| :=
            w5_lipschitz_of_deriv_bound hφ hL _ _
      _ = L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ)) := by
            congr 1
            rw [show a * (t + σ * (n : ℝ)) -
              (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ)) =
              σ * (n : ℝ) * (a - (p : ℝ) / (N : ℝ)) by ring]
            rw [abs_mul, abs_mul, hσabs, abs_of_nonneg (Nat.cast_nonneg _)]
            ring
  have hsum :
      |(∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) -
        ∑ n ∈ Finset.Icc 1 N,
          φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))|
      ≤ ∑ n ∈ Finset.Icc 1 N,
          L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = |∑ n ∈ Finset.Icc 1 N,
            (φ (a * (t + σ * (n : ℝ))) -
              φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ)))| := by
            congr 1
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            |φ (a * (t + σ * (n : ℝ))) -
              φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            exact hterm n
  have hsumval :
      ∑ n ∈ Finset.Icc 1 N, L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ)) ≤ L := by
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hterms :
        ∑ n ∈ Finset.Icc 1 N,
          L * (|a - (p : ℝ) / (N : ℝ)| * (n : ℝ))
          ≤ ∑ _n ∈ Finset.Icc 1 N, L * (|a - (p : ℝ) / (N : ℝ)| * (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n ≤ N := (Finset.mem_Icc.mp hn).2
      gcongr
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, L * (|a - (p : ℝ) / (N : ℝ)| * (N : ℝ)) := hterms
      _ = L * (|a - (p : ℝ) / (N : ℝ)| * (N : ℝ) * (N : ℝ)) := by
            simp [Finset.sum_const, Nat.card_Icc, Nat.sub_add_cancel hN,
              nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ L := by
            have hsq : |a - (p : ℝ) / (N : ℝ)| * (N : ℝ) * (N : ℝ) ≤ 1 := by
              have hfirst := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (N : ℝ))
              calc
                _ = (|a - (p : ℝ) / (N : ℝ)| * (N : ℝ)) * (N : ℝ) := by ring
                _ ≤ ((1 / (N : ℝ) ^ 2) * (N : ℝ)) * (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hfirst (by positivity)
                _ = 1 := by field_simp
            calc
              _ ≤ L * 1 := mul_le_mul_of_nonneg_left hsq hL0
              _ = L := by ring
  exact le_trans hsum hsumval

/-- The left-endpoint quadrature rule on a uniform grid has error at most one
Lipschitz constant. -/
theorem w5_uniform_grid_sum {φ : ℝ → ℝ} {L : ℝ} {N : ℕ}
    (hper : Function.Periodic φ 1)
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hL : ∀ x, |deriv φ x| ≤ L) (hN : 0 < N) (x : ℝ) :
    |(∑ k ∈ Finset.range N, φ (x + (k : ℝ) / (N : ℝ))) -
      (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y)| ≤ L := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ y).continuousAt
  let a : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
  let g : ℝ → ℝ := fun y => φ (x + y)
  have hgcont : Continuous g := hcont.comp (continuous_const.add continuous_id)
  have hG' : (∫ y in (0 : ℝ)..1, g y) = ∫ y in (0 : ℝ)..1, φ y := by
    calc
      (∫ y in (0 : ℝ)..1, g y) = ∫ y in x..1 + x, φ y := by
        dsimp [g]
        calc
          (∫ y in (0 : ℝ)..1, φ (x + y)) = ∫ y in (0 : ℝ)..1, φ (y + x) := by
            congr 1
            funext y
            exact congrArg φ (add_comm x y)
          _ = ∫ y in 0 + x..1 + x, φ y := intervalIntegral.integral_comp_add_right (f := φ) x
          _ = ∫ y in x..1 + x, φ y := by congr 2 <;> simp
      _ = ∫ y in (0 : ℝ)..1, φ y := by
        have hp := hper.intervalIntegral_add_eq x 0
        rw [show x + 1 = 1 + x by ring, zero_add] at hp
        exact hp
  have hseg (k : ℕ) :
      |∫ y in a k..a (k + 1), (φ (x + a k) - φ (x + y))| ≤
        L / (N : ℝ) ^ 2 := by
    have hbound : ∀ y ∈ Set.uIoc (a k) (a (k + 1)),
        ‖φ (x + a k) - φ (x + y)‖ ≤ L / (N : ℝ) := by
      intro y hy
      have ha : a k ≤ a (k + 1) := by
        dsimp [a]
        gcongr
        exact Nat.le_succ k
      have hylo : a k ≤ y := by
        have hh := hy.1
        exact le_of_lt (by simpa [Set.uIoc, min_eq_left ha] using hh)
      have hyhi : y ≤ a (k + 1) := by
        have hh := hy.2
        simpa [Set.uIoc, max_eq_right ha] using hh
      have hdist : |(x + y) - (x + a k)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        dsimp [a] at hylo hyhi ⊢
        have hk : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
        rw [Nat.cast_add, Nat.cast_one] at hyhi
        have hstep : (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) =
            ((k : ℝ) + 1) / (N : ℝ) := by ring
        rw [← hstep] at hyhi
        linarith
      calc
        ‖φ (x + a k) - φ (x + y)‖ =
            |φ (x + a k) - φ (x + y)| := by rw [Real.norm_eq_abs]
        _ ≤ L * |(x + y) - (x + a k)| := by
          simpa [abs_sub_comm] using w5_lipschitz_of_deriv_bound hφ hL (x + y) (x + a k)
        _ ≤ L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hL0
        _ = L / (N : ℝ) := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => φ (x + a k) - φ (x + y)) (C := L / (N : ℝ)) hbound
    have hlen : |a (k + 1) - a k| = 1 / (N : ℝ) := by
      dsimp [a]
      rw [Nat.cast_add, Nat.cast_one]
      rw [show (↑k + 1) / (N : ℝ) - ↑k / (N : ℝ) = 1 / (N : ℝ) by
        field_simp [ne_of_gt hNr]; ring]
      rw [abs_of_pos (by positivity : 0 < (1 / (N : ℝ)))]
    calc
      _ ≤ (L / (N : ℝ)) * |a (k + 1) - a k| := by simpa [Real.norm_eq_abs] using hI
      _ = L / (N : ℝ) ^ 2 := by rw [hlen]; field_simp
  have hsegEq (k : ℕ) :
      (∫ y in a k..a (k + 1), (φ (x + a k) - φ (x + y))) =
        φ (x + a k) / (N : ℝ) - ∫ y in a k..a (k + 1), g y := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => φ (x + a k)) MeasureTheory.volume
        (a k) (a (k + 1)))
      (hgcont.intervalIntegrable (a k) (a (k + 1)))]
    have hconst : (∫ _y in a k..a (k + 1), φ (x + a k)) =
        φ (x + a k) / (N : ℝ) := by
      simp only [intervalIntegral.integral_const]
      dsimp [a]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hconst]
  have hsumInt :
      (∑ k ∈ Finset.range N,
        ∫ y in a k..a (k + 1), g y) = ∫ y in (0 : ℝ)..1, g y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)]
    · have ha0 : a 0 = 0 := by simp [a]
      have haN : a N = 1 := by
        dsimp [a]
        exact div_self (by exact_mod_cast hN.ne')
      rw [ha0, haN]
    · intro k hk
      exact hgcont.intervalIntegrable _ _
  let S : ℝ := ∑ k ∈ Finset.range N, φ (x + (k : ℝ) / (N : ℝ))
  have hsumEq :
      (∑ k ∈ Finset.range N,
        ∫ y in a k..a (k + 1), (φ (x + a k) - φ (x + y))) =
        S / (N : ℝ) - ∫ y in (0 : ℝ)..1, g y := by
    calc
      _ = ∑ k ∈ Finset.range N,
            (φ (x + a k) / (N : ℝ) - ∫ y in a k..a (k + 1), g y) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hsegEq k
      _ = S / (N : ℝ) - ∫ y in (0 : ℝ)..1, g y := by
              rw [Finset.sum_sub_distrib, hsumInt]
              calc
                (∑ k ∈ Finset.range N, φ (x + a k) / (N : ℝ)) -
                    ∫ y in (0 : ℝ)..1, g y =
                    (∑ k ∈ Finset.range N, φ (x + (k : ℝ) / (N : ℝ))) / (N : ℝ) -
                      ∫ y in (0 : ℝ)..1, g y := by
                        congr 1
                        rw [Finset.sum_div]
                _ = S / (N : ℝ) - ∫ y in (0 : ℝ)..1, g y := by rfl
  have herr :
      |(S / (N : ℝ)) - ∫ y in (0 : ℝ)..1, g y| ≤ L / (N : ℝ) := by
    calc
      _ = |∑ k ∈ Finset.range N,
          ∫ y in a k..a (k + 1), (φ (x + a k) - φ (x + y))| := by rw [hsumEq]
      _ ≤ ∑ k ∈ Finset.range N,
          |∫ y in a k..a (k + 1), (φ (x + a k) - φ (x + y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, L / (N : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          exact hseg k
      _ = L / (N : ℝ) := by
          have hconst :
              (∑ _k ∈ Finset.range N, L / (N : ℝ) ^ 2) =
                (N : ℝ) * (L / (N : ℝ) ^ 2) := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hconst]
          field_simp [ne_of_gt hNr]
  have herrI : |S / (N : ℝ) - ∫ y in (0 : ℝ)..1, φ y| ≤ L / (N : ℝ) := by
    rw [← hG']
    exact herr
  calc
    |S - (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y)| =
        (N : ℝ) * |S / (N : ℝ) - ∫ y in (0 : ℝ)..1, φ y| := by
          rw [show S - (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y) =
            (N : ℝ) * (S / (N : ℝ) - ∫ y in (0 : ℝ)..1, φ y) by field_simp]
          rw [abs_mul, abs_of_pos hNr]
    _ ≤ (N : ℝ) * (L / (N : ℝ)) := mul_le_mul_of_nonneg_left herrI hNr.le
    _ = L := by field_simp

/-- Reindex the integers `1,…,N` by the finite set `Fin N`. -/
theorem w5_sum_Icc_fin {β : Type*} [AddCommMonoid β] {N : ℕ}
    (f : ℕ → β) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i : Fin N, f (i.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) N]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N 1]
  rfl

/-- A coprime rational grid visits every point of the uniform `N`-grid once. -/
theorem w5_coprime_grid_sum {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    {N : ℕ} (hN : 0 < N) (p σ : ℤ) (hcop : IsCoprime p (N : ℤ))
    (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    (∑ i : Fin N, φ (x + (σ : ℝ) * ((i.val + 1 : ℕ) : ℝ) * (p : ℝ) / (N : ℝ))) =
      ∑ i : Fin N, φ (x + (i.val : ℝ) / (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let N := k + 1
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hσcop : IsCoprime σ (N : ℤ) := by
    rcases hσ with h | h
    · subst σ
      exact ⟨1, 0, by simp⟩
    · subst σ
      exact ⟨-1, 0, by simp⟩
  have hsp : IsCoprime (σ * p) (N : ℤ) := hσcop.mul_left hcop
  let e : Fin N ≃+* ZMod N := ZMod.finEquiv N
  let u : (ZMod N)ˣ := ZMod.unitOfIsCoprime (σ * p) hsp
  let perm : Fin N ≃ Fin N :=
    e.toEquiv.trans ((Equiv.addRight (1 : ZMod N)).trans
      (u.mulLeft.trans e.symm.toEquiv))
  have hterm (i : Fin N) :
      φ (x + (σ : ℝ) * ((i.val + 1 : ℕ) : ℝ) * (p : ℝ) / (N : ℝ)) =
        φ (x + (perm i).val / (N : ℝ)) := by
    have hz : ((perm i).val : ZMod N) =
        ((σ * p * ((i.val + 1 : ℕ) : ℤ)) : ZMod N) := by
      calc
        ((perm i).val : ZMod N) = e (perm i) := by
          calc
            _ = ((e (perm i)).val : ZMod N) := by rw [show (e (perm i)).val = (perm i).val by rfl]
            _ = e (perm i) := ZMod.natCast_zmod_val _
        _ = u * (e i + 1) := by
          simp [perm]
        _ = ((σ * p * ((i.val + 1 : ℕ) : ℤ)) : ZMod N) := by
          have hei : e i = (i.val : ZMod N) := by
            calc
              e i = ((e i).val : ZMod N) := (ZMod.natCast_zmod_val _).symm
              _ = (i.val : ZMod N) := by rw [show (e i).val = i.val by rfl]
          rw [hei]
          simp [u, ZMod.coe_unitOfIsCoprime, Int.cast_mul, Nat.cast_add,
            Int.cast_add, mul_assoc] <;> norm_cast <;> ring
    have hmod : ((perm i).val : ℤ) ≡ σ * p * ((i.val + 1 : ℕ) : ℤ) [ZMOD N] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simpa only [Int.cast_natCast, Int.cast_mul] using hz
    obtain ⟨q, hq⟩ := hmod.dvd
    have hqR : (σ : ℝ) * (p : ℝ) * ((i.val + 1 : ℕ) : ℝ) -
        ((perm i).val : ℝ) = (N : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hshift :
        (σ : ℝ) * ((i.val + 1 : ℕ) : ℝ) * (p : ℝ) / (N : ℝ) =
          ((perm i).val : ℝ) / (N : ℝ) + (q : ℝ) := by
      have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
      nlinarith [hqR]
    have hpq : Function.Periodic φ ((q : ℝ)) := by
      simpa only [zsmul_eq_mul, mul_one] using hper.zsmul q
    calc
      φ (x + (σ : ℝ) * ((i.val + 1 : ℕ) : ℝ) * (p : ℝ) / (N : ℝ)) =
          φ (x + ((perm i).val : ℝ) / (N : ℝ) + (q : ℝ)) := by
            rw [hshift]
            congr 1
            ring
      _ = φ (x + ((perm i).val : ℝ) / (N : ℝ)) :=
            hpq (x + ((perm i).val : ℝ) / (N : ℝ))
  calc
    _ = ∑ i : Fin N, φ (x + (perm i).val / (N : ℝ)) := by
          apply Fintype.sum_congr
          intro i
          exact hterm i
    _ = ∑ i : Fin N, φ (x + (i.val : ℝ) / (N : ℝ)) := by
          exact Equiv.sum_comp perm (fun i => φ (x + (i.val : ℝ) / (N : ℝ)))

/-- The Riemann-sum estimate in Lemma 2.4 / equation (riemsum). -/
theorem w5_riemann_sum {φ : ℝ → ℝ} {L a : ℝ} {p : ℤ} {N : ℕ}
    (hper : Function.Periodic φ 1)
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hL : ∀ x, |deriv φ x| ≤ L)
    (hN : 1 ≤ N)
    (ha : |a - (p : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) ^ 2)
    (hcop : IsCoprime p (N : ℤ))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    |(∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) -
      (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y)| ≤ 2 * L := by
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  obtain ⟨σz, hσz, hσzr⟩ : ∃ σz : ℤ, (σz = 1 ∨ σz = -1) ∧ (σz : ℝ) = σ := by
    rcases hσ with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  let x := a * t
  let Srat : ℝ := ∑ n ∈ Finset.Icc 1 N,
    φ (a * t + σ * (n : ℝ) * (p : ℝ) / (N : ℝ))
  let Sgrid : ℝ := ∑ i : Fin N, φ (x + (i.val : ℝ) / (N : ℝ))
  have hpert :
      |(∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) - Srat| ≤ L := by
    simpa only [Srat] using w5_riemann_perturb_sum hφ hL hN ha σ hσ t
  have hrat : Srat = Sgrid := by
    simp only [Srat, Sgrid]
    rw [w5_sum_Icc_fin]
    rw [← hσzr]
    exact w5_coprime_grid_sum hper hNpos p σz hcop hσz x
  have hgrid : |Sgrid - (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y)| ≤ L := by
    have h := w5_uniform_grid_sum hper hφ hL hNpos x
    rw [← Fin.sum_univ_eq_sum_range (fun k => φ (x + (k : ℝ) / (N : ℝ))) N] at h
    exact h
  have := abs_add_le ((∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) - Srat)
    (Sgrid - (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y))
  have e : ((∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) - Srat) +
      (Sgrid - (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y)) =
      (∑ n ∈ Finset.Icc 1 N, φ (a * (t + σ * (n : ℝ)))) -
        (N : ℝ) * (∫ y in (0 : ℝ)..1, φ y) := by rw [hrat]; ring
  rw [e] at this
  linarith

theorem w5_e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

theorem w5_e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

/-- the squared distance as an explicit trigonometric polynomial -/
def w5G (ρ : ℂ) (x : ℝ) : ℝ :=
  (Real.cos (2 * Real.pi * x) - ρ.re) ^ 2 + (Real.sin (2 * Real.pi * x) - ρ.im) ^ 2

theorem w5_norm_sq (ρ : ℂ) (x : ℝ) : ‖e x - ρ‖ ^ 2 = w5G ρ x := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [w5G, Complex.sub_re, Complex.sub_im, w5_e_re, w5_e_im]
  ring

theorem w5_norm_lower (ρ : ℂ) (x : ℝ) : |1 - ‖ρ‖| ≤ ‖e x - ρ‖ := by
  have h := abs_norm_sub_norm_le (e x) ρ
  rwa [norm_e] at h

theorem w5_G_pos {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) (x : ℝ) : 0 < w5G ρ x := by
  have h1 : 0 < |1 - ‖ρ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hρ))
  have h2 := w5_norm_lower ρ x
  rw [← w5_norm_sq]
  have : 0 < ‖e x - ρ‖ := lt_of_lt_of_le h1 h2
  positivity

theorem w5_phi_eq {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) (x : ℝ) :
    Real.log ‖e x - ρ‖ = (1 / 2) * Real.log (w5G ρ x) := by
  have h1 : 0 < |1 - ‖ρ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hρ))
  have hn : 0 < ‖e x - ρ‖ := lt_of_lt_of_le h1 (w5_norm_lower ρ x)
  rw [← w5_norm_sq, Real.log_pow]
  push_cast
  ring

theorem w5_hasDerivAt_G (ρ : ℂ) (x : ℝ) :
    HasDerivAt (w5G ρ)
      (4 * Real.pi * (ρ.re * Real.sin (2 * Real.pi * x) - ρ.im * Real.cos (2 * Real.pi * x))) x := by
  have hθ : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hc := hθ.cos
  have hs := hθ.sin
  have := ((hc.sub_const ρ.re).pow 2).add ((hs.sub_const ρ.im).pow 2)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_ 
  · simp only [Nat.cast_ofNat]
    ring_nf
  · exact Filter.Eventually.of_forall fun y => rfl

theorem w5_phi_periodic (ρ : ℂ) : Function.Periodic (fun x : ℝ => Real.log ‖e x - ρ‖) 1 := by
  intro x
  have : e (x + 1) = e x := by
    unfold e
    rw [show (2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_periodic _
  simp [this]


theorem w5_phi_contDiff {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) :
    ContDiff ℝ 1 (fun x : ℝ => Real.log ‖e x - ρ‖) := by
  have hG : ContDiff ℝ 1 (w5G ρ) := by unfold w5G; fun_prop
  have : (fun x : ℝ => Real.log ‖e x - ρ‖) = fun x => (1 / 2) * Real.log (w5G ρ x) := by
    funext x; exact w5_phi_eq hρ x
  rw [this]
  exact contDiff_const.mul (hG.log fun x => (w5_G_pos hρ x).ne')

theorem w5_phi_deriv_bound {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) (x : ℝ) :
    |deriv (fun x : ℝ => Real.log ‖e x - ρ‖) x| ≤ 2 * Real.pi / |1 - ‖ρ‖| := by
  have hGp := w5_G_pos hρ x
  have hd : HasDerivAt (fun x : ℝ => Real.log ‖e x - ρ‖)
      ((1 / 2) * ((4 * Real.pi * (ρ.re * Real.sin (2 * Real.pi * x) -
        ρ.im * Real.cos (2 * Real.pi * x))) / w5G ρ x)) x := by
    have : (fun x : ℝ => Real.log ‖e x - ρ‖) = fun x => (1 / 2) * Real.log (w5G ρ x) := by
      funext x; exact w5_phi_eq hρ x
    rw [this]
    exact ((w5_hasDerivAt_G ρ x).log hGp.ne').const_mul (1 / 2)
  rw [hd.deriv]
  set n := ‖e x - ρ‖ with hn
  have h1 : 0 < |1 - ‖ρ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hρ))
  have hnl : |1 - ‖ρ‖| ≤ n := w5_norm_lower ρ x
  have hnpos : 0 < n := lt_of_lt_of_le h1 hnl
  have hG : w5G ρ x = n ^ 2 := (w5_norm_sq ρ x).symm
  set c := Real.cos (2 * Real.pi * x)
  set s := Real.sin (2 * Real.pi * x)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcr : (ρ.re * s - ρ.im * c) ^ 2 ≤ n ^ 2 := by
    rw [← hG]; unfold w5G
    nlinarith [sq_nonneg ((c - ρ.re) * c + (s - ρ.im) * s)]
  have hcr' : |ρ.re * s - ρ.im * c| ≤ n := abs_le_of_sq_le_sq hcr hnpos.le
  rw [hG]
  have : (1 / 2) * (4 * Real.pi * (ρ.re * s - ρ.im * c) / n ^ 2) =
      2 * Real.pi * (ρ.re * s - ρ.im * c) / n ^ 2 := by ring
  rw [this, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi),
    abs_of_pos (by positivity : 0 < n ^ 2)]
  calc 2 * Real.pi * |ρ.re * s - ρ.im * c| / n ^ 2 ≤ 2 * Real.pi * n / n ^ 2 := by
        gcongr
    _ = 2 * Real.pi / n := by field_simp
    _ ≤ 2 * Real.pi / |1 - ‖ρ‖| := by gcongr

/-- eq:offcircle-ratio-2 -/
theorem w5_offcircle_ratio {ρ : ℂ} (hρ : ‖ρ‖ ≠ 1) {a : ℝ} {p : ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ha : |a - (p : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) ^ 2)
    (hcop : IsCoprime p (N : ℤ)) (t₀ t₁ : ℝ) :
    Real.exp (-(4 * (2 * Real.pi / |1 - ‖ρ‖|))) ≤
      (∏ n ∈ Finset.Icc (-(N : ℤ)) (-1), ‖e (a * (t₁ + n)) - ρ‖) /
        ∏ n ∈ Finset.Icc 1 N, ‖e (a * (t₀ + n)) - ρ‖ ∧
    (∏ n ∈ Finset.Icc (-(N : ℤ)) (-1), ‖e (a * (t₁ + n)) - ρ‖) /
        ∏ n ∈ Finset.Icc 1 N, ‖e (a * (t₀ + n)) - ρ‖ ≤
      Real.exp (4 * (2 * Real.pi / |1 - ‖ρ‖|)) := by
  set L := 2 * Real.pi / |1 - ‖ρ‖| with hL
  set φ : ℝ → ℝ := fun x => Real.log ‖e x - ρ‖ with hφ
  have h1 : 0 < |1 - ‖ρ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hρ))
  have hpos : ∀ x, 0 < ‖e x - ρ‖ := fun x => lt_of_lt_of_le h1 (w5_norm_lower ρ x)
  have hdiff : ∀ x, DifferentiableAt ℝ φ x := fun x =>
    ((w5_phi_contDiff hρ).differentiable one_ne_zero) x
  have hb : ∀ x, |deriv φ x| ≤ L := w5_phi_deriv_bound hρ
  have hper := w5_phi_periodic ρ
  have hA := w5_riemann_sum hper hdiff hb hN ha hcop 1 (Or.inl rfl) t₀
  have hB := w5_riemann_sum hper hdiff hb hN ha hcop (-1) (Or.inr rfl) t₁
  -- reindex the negative product
  have hprod : (∏ n ∈ Finset.Icc (-(N : ℤ)) (-1), ‖e (a * (t₁ + n)) - ρ‖) =
      ∏ m ∈ Finset.Icc 1 N, ‖e (a * (t₁ + (-1) * (m : ℝ))) - ρ‖ := by
    refine Finset.prod_nbij' (fun n => (-n).toNat) (fun m => -(m : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro m hm; simp
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      congr 3
      have h2 : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by exact_mod_cast this
      rw [h2]; ring
  rw [hprod]
  set P := ∏ m ∈ Finset.Icc 1 N, ‖e (a * (t₁ + (-1) * (m : ℝ))) - ρ‖
  set Q := ∏ n ∈ Finset.Icc 1 N, ‖e (a * (t₀ + n)) - ρ‖
  have hP : 0 < P := Finset.prod_pos fun m _ => hpos _
  have hQ : 0 < Q := Finset.prod_pos fun m _ => hpos _
  have hlogP : Real.log P = ∑ n ∈ Finset.Icc 1 N, φ (a * (t₁ + (-1) * (n : ℝ))) := by
    rw [Real.log_prod fun m _ => (hpos _).ne']
  have hlogQ : Real.log Q = ∑ n ∈ Finset.Icc 1 N, φ (a * (t₀ + 1 * (n : ℝ))) := by
    rw [Real.log_prod fun m _ => (hpos _).ne']
    simp [φ]
  have hlog : Real.log (P / Q) = Real.log P - Real.log Q := Real.log_div hP.ne' hQ.ne'
  have hle : |Real.log (P / Q)| ≤ 4 * L := by
    rw [hlog, hlogP, hlogQ]
    have := abs_le.mp hA
    have := abs_le.mp hB
    rw [abs_le]; constructor <;> linarith
  have hPQ : 0 < P / Q := div_pos hP hQ
  have hl := abs_le.mp hle
  constructor
  · rw [← Real.exp_log hPQ]; exact Real.exp_le_exp.mpr hl.1
  · rw [← Real.exp_log hPQ]; exact Real.exp_le_exp.mpr hl.2

section Pullback

open MeasureTheory Set

/-- the periodic set `{u | fract u ∈ A}` -/
def w5Per (A : Set ℝ) : Set ℝ := {u | Int.fract u ∈ A}

theorem w5Per_meas {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (w5Per A) :=
  measurableSet_preimage measurable_fract hA

theorem w5_vol_per_Ioc {A : Set ℝ} (hA : MeasurableSet A) (hA1 : A ⊆ Icc 0 1)
    (x : ℝ) (n : ℕ) :
    volume (w5Per A ∩ Ioc x (x + n)) ≤ n * volume A := by
  have hB := w5Per_meas hA
  have hper : Function.Periodic ((w5Per A).indicator (1 : ℝ → ℝ)) 1 := by
    intro u
    by_cases h : u ∈ w5Per A
    · have : u + 1 ∈ w5Per A := by simpa [w5Per] using h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem this]
    · have : u + 1 ∉ w5Per A := by simpa [w5Per] using h
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem this]
  have hint : ∀ x T : ℝ, 0 ≤ T →
      ∫ y in x..x + T, (w5Per A).indicator (1 : ℝ → ℝ) y =
        (volume (w5Per A ∩ Ioc x (x + T))).toReal := by
    intro x T hT
    rw [intervalIntegral.integral_of_le (by linarith)]
    have := integral_indicator_one (μ := volume.restrict (Ioc x (x + T))) hB
    rw [Measure.real, Measure.restrict_apply hB] at this
    exact this
  have hii : ∀ t₁ t₂ : ℝ, IntervalIntegrable ((w5Per A).indicator (1 : ℝ → ℝ)) volume t₁ t₂ := by
    intro t₁ t₂
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((measurable_one.indicator hB).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    by_cases h : y ∈ w5Per A <;> simp [h]
  have hint0 : ∫ y in (0:ℝ)..1, (w5Per A).indicator (1 : ℝ → ℝ) y =
      (volume (w5Per A ∩ Ioc 0 1)).toReal := by simpa using hint 0 1 zero_le_one
  have h1 := hper.intervalIntegral_add_zsmul_eq (n : ℤ) x hii
  have h0 := hper.intervalIntegral_add_eq x 0
  rw [zero_add] at h0
  have hn : ((n : ℤ) • (1 : ℝ)) = (n : ℝ) := by simp
  rw [hn, hint x n (Nat.cast_nonneg n), h0, hint0] at h1
  have hfin : volume (w5Per A ∩ Ioc x (x + n)) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (by simp)
  have hfin' : volume (w5Per A ∩ Ioc 0 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (by simp)
  have hsub : w5Per A ∩ Ioc 0 1 ⊆ A ∪ {1} := by
    rintro u ⟨hu, hu0, hu1⟩
    rcases hu1.eq_or_lt with h | h
    · right; exact h
    · left
      have : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu0.le, h⟩
      simpa [w5Per, this] using hu
  have hle : volume (w5Per A ∩ Ioc 0 1) ≤ volume A := by
    calc _ ≤ volume (A ∪ {1}) := measure_mono hsub
      _ ≤ volume A + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = volume A := by simp
  have hAfin : volume A < ⊤ := lt_of_le_of_lt (measure_mono hA1) (by simp)
  have h2 : (volume (w5Per A ∩ Ioc x (x + n))).toReal ≤ (n : ℝ) * (volume A).toReal := by
    rw [h1]
    simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hAfin.ne hle) (Nat.cast_nonneg n)
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hAfin.ne]
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal ((n : ℝ) * (volume A).toReal) :=
        ENNReal.ofReal_le_ofReal h2
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]; simp


/-- Pullback bound for the fractional-part map along `t ↦ σ (s - a t)`. -/
theorem w5_measure_fract_pullback {a : ℝ} (ha : 0 < a) (s : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {A : Set ℝ} (hA : MeasurableSet A) (hA1 : A ⊆ Icc 0 1) :
    volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract (σ * (s - a * t)) ∈ A} ≤
      ENNReal.ofReal ((⌈a⌉ : ℝ) / a) * volume A := by
  have hB := w5Per_meas hA
  -- affine change of variables
  obtain ⟨c, d, m, hc, hcd, hJ⟩ : ∃ c d m : ℝ, |c| = a ∧ (∀ t, σ * (s - a * t) = c * t + d) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 ↔ c * t + d ∈ Icc m (m + a)) := by
    rcases hσ with h | h
    · refine ⟨-a, s, s - a, by simp [abs_of_pos ha], fun t => by simp [h]; ring, fun t => ?_⟩
      simp only [mem_Icc]; constructor
      · rintro ⟨h0, h1⟩; constructor <;> nlinarith
      · rintro ⟨h0, h1⟩; constructor <;> nlinarith
    · refine ⟨a, -s, -s, by simp [abs_of_pos ha], fun t => by simp [h]; ring, fun t => ?_⟩
      simp only [mem_Icc]; constructor
      · rintro ⟨h0, h1⟩; constructor <;> nlinarith
      · rintro ⟨h0, h1⟩; constructor <;> nlinarith
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc; linarith
  have hset : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ Int.fract (σ * (s - a * t)) ∈ A} =
      (fun t => c * t) ⁻¹' ((fun u => u + d) ⁻¹' (w5Per A ∩ Icc m (m + a))) := by
    ext t
    simp only [mem_setOf_eq, mem_preimage, mem_inter_iff, w5Per, hcd, hJ t]
    tauto
  rw [hset, Real.volume_preimage_mul_left hc0, measure_preimage_add_right, abs_inv, hc]
  -- cover the window by n periods
  set n : ℕ := ⌈a⌉.toNat with hn
  have hnc : (n : ℝ) = (⌈a⌉ : ℝ) := by
    have : (0 : ℤ) ≤ ⌈a⌉ := Int.ceil_nonneg ha.le
    rw [hn]; exact_mod_cast Int.toNat_of_nonneg this
  have han : a ≤ (n : ℝ) := by rw [hnc]; exact Int.le_ceil a
  have hsub : w5Per A ∩ Icc m (m + a) ⊆ w5Per A ∩ Icc m (m + n) :=
    inter_subset_inter_right _ (Icc_subset_Icc_right (by linarith))
  have h3 : volume (w5Per A ∩ Icc m (m + n)) = volume (w5Per A ∩ Ioc m (m + n)) := by
    apply measure_congr
    exact ae_eq_set_inter (Filter.Eventually.of_forall fun _ => Iff.rfl) Ioc_ae_eq_Icc.symm
  have h4 := w5_vol_per_Ioc hA hA1 m n
  have : volume (w5Per A ∩ Icc m (m + a)) ≤ n * volume A :=
    (measure_mono hsub).trans (h3 ▸ h4)
  calc ENNReal.ofReal a⁻¹ * volume (w5Per A ∩ Icc m (m + a))
      ≤ ENNReal.ofReal a⁻¹ * (n * volume A) := by gcongr
    _ = ENNReal.ofReal ((⌈a⌉ : ℝ) / a) * volume A := by
        rw [← mul_assoc, ← hnc]
        congr 1
        rw [show ((n : ENNReal)) = ENNReal.ofReal (n : ℝ) by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end Pullback

end HRTSym

end

end
