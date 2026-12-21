module

public import Mathlib
public import HRTSym.Infra.DZ.NearFactors
public import HRTSym.Infra.DZ.SignedBlock
public import HRTSym.Infra.DZ.BlockError

public section
noncomputable section
namespace HRTSym

/-- Counting exceptional points of a translated rational grid. Three possible
nearest integers suffice, including all rounding ties. -/
theorem dz_grid_exception_count (M : ℤ) (hM : 0 < M) (u ε : ℝ) (B : ℕ)
    (hεB : ε * M ≤ B) :
    ((Finset.Ico (0 : ℤ) M).filter
      (fun r : ℤ => distInt (u + (r : ℝ) / M) ≤ ε)).card ≤ 3 * (2 * B + 2) := by
  classical
  let s := (Finset.Ico (0 : ℤ) M).filter
    (fun r : ℤ => distInt (u + (r : ℝ) / M) ≤ ε)
  let f := fun r : ℤ => round (u + (r : ℝ) / M)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmaps : (s : Set ℤ).MapsTo f (Finset.Icc ⌊u⌋ (⌊u⌋ + 2)) := by
    intro r hr
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr0, hrM⟩ := Finset.mem_Ico.mp hr
    have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have hrM' : (r : ℝ) < M := by exact_mod_cast hrM
    have hl : 0 ≤ (r : ℝ) / M := div_nonneg hr0' hMr.le
    have hu : (r : ℝ) / M < 1 := (div_lt_one hMr).mpr hrM'
    have hf := Int.floor_le u
    have hg := Int.lt_floor_add_one u
    have hrl := sub_half_lt_round (u + (r : ℝ) / M)
    have hru := round_le_add_half (u + (r : ℝ) / M)
    apply Finset.mem_Icc.mpr
    constructor
    · have : (⌊u⌋ : ℝ) - 1 < (f r : ℝ) := by dsimp [f]; linarith
      have : ⌊u⌋ - 1 < f r := by exact_mod_cast this
      omega
    · have : (f r : ℝ) < (⌊u⌋ : ℝ) + 3 := by dsimp [f]; linarith
      have : f r < ⌊u⌋ + 3 := by exact_mod_cast this
      omega
  change s.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ m ∈ Finset.Icc ⌊u⌋ (⌊u⌋ + 2), (2 * B + 2) := by
      apply Finset.sum_le_sum
      intro m hm
      apply dz_integer_window_card _ ((M : ℝ) * (m - u)) B
      intro r hr
      obtain ⟨hrs, hfm⟩ := Finset.mem_filter.mp hr
      have hsep := (Finset.mem_filter.mp hrs).2
      change |u + (r : ℝ) / M - (f r : ℝ)| ≤ ε at hsep
      rw [hfm] at hsep
      have he : |(M : ℝ) * (m - u) - r| =
          M * |u + (r : ℝ) / M - m| := by
        have he : (M : ℝ) * (m - u) - r =
            -(M * (u + (r : ℝ) / M - m)) := by field_simp; ring
        rw [he, abs_neg, abs_mul, abs_of_pos hMr]
      rw [he]
      exact (mul_le_mul_of_nonneg_left hsep hMr.le).trans (by nlinarith)
    _ = _ := by
      have hc : (Finset.Icc ⌊u⌋ (⌊u⌋ + 2)).card = 3 := by
        rw [Int.card_Icc]
        omega
      simp [hc]

/-- Multiplication by a coprime numerator does not increase the exceptional
count. This is the rational-grid permutation needed in the DZ blocks. -/
theorem dz_coprime_grid_exception_count (M c : ℤ) (hM : 0 < M)
    (hc : IsCoprime c M) (u ε : ℝ) (B : ℕ) (hεB : ε * M ≤ B) :
    ((Finset.Ico (0 : ℤ) M).filter
      (fun r : ℤ => distInt (u + (c : ℝ) * r / M) ≤ ε)).card ≤
        3 * (2 * B + 2) := by
  classical
  let s := (Finset.Ico (0 : ℤ) M).filter
    (fun r : ℤ => distInt (u + (c : ℝ) * r / M) ≤ ε)
  let t := (Finset.Ico (0 : ℤ) M).filter
    (fun r : ℤ => distInt (u + (r : ℝ) / M) ≤ ε)
  obtain ⟨a, b, hab⟩ := hc
  have hm : M ≠ 0 := ne_of_gt hM
  have hmaps : ∀ r ∈ s, (c * r) % M ∈ t := by
    intro r hr
    have hh := (Finset.mem_filter.mp hr).2
    have hf := dz_fract_residue u 1 (c * r) M hm
    simp only [Int.cast_mul, Int.cast_one, one_mul] at hf
    have hd : distInt (u + (c : ℝ) * r / M) =
        distInt (u + (((c * r) % M : ℤ) : ℝ) / M) := by
      simp only [distInt, abs_sub_round_eq_min, hf]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm, Int.emod_lt_of_pos _ hM⟩, ?_⟩
    rwa [← hd]
  have hinj : Set.InjOn (fun r : ℤ => (c * r) % M) (s : Set ℤ) := by
    intro r hr v hv he
    have hrI := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
    have hvI := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
    have hi (z : ℤ) : a * (c * z) + b * M * z = z := by
      linear_combination z * hab
    have he' : (a * (c * r) + b * M * r) % M =
        (a * (c * v) + b * M * v) % M := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_self, mul_zero, zero_mul,
        Int.zero_emod, add_zero, Int.emod_emod, he]
    simpa only [hi, Int.emod_eq_of_lt hrI.1 hrI.2,
      Int.emod_eq_of_lt hvI.1 hvI.2] using he'
  change s.card ≤ _
  exact (Finset.card_le_card_of_injOn (fun r : ℤ => (c * r) % M) hmaps hinj).trans
    (dz_grid_exception_count M hM u ε B hεB)

/-- Extend the exceptional-grid count to any index set with bounded residue
multiplicity, as occurs when a block spans several periods. -/
theorem dz_periodic_exception_count (s : Finset ℤ) (M c : ℤ) (hM : 0 < M)
    (hc : IsCoprime c M) (u ε : ℝ) (B T : ℕ) (hεB : ε * M ≤ B)
    (hT : ∀ r ∈ Finset.Ico (0 : ℤ) M,
      (s.filter (fun j => j % M = r)).card ≤ T) :
    (s.filter (fun j : ℤ => distInt (u + (c : ℝ) * j / M) ≤ ε)).card ≤
      3 * (2 * B + 2) * T := by
  classical
  let bad := s.filter (fun j : ℤ => distInt (u + (c : ℝ) * j / M) ≤ ε)
  let residues := (Finset.Ico (0 : ℤ) M).filter
    (fun r : ℤ => distInt (u + (c : ℝ) * r / M) ≤ ε)
  have hm : M ≠ 0 := ne_of_gt hM
  have hmaps : (bad : Set ℤ).MapsTo (fun j => j % M) residues := by
    intro j hj
    have hsep := (Finset.mem_filter.mp hj).2
    have hf := dz_fract_residue u c j M hm
    have hd : distInt (u + (c : ℝ) * j / M) =
        distInt (u + (c : ℝ) * ((j % M : ℤ) : ℝ) / M) := by
      simp only [distInt, abs_sub_round_eq_min, hf]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm, Int.emod_lt_of_pos _ hM⟩, ?_⟩
    rwa [← hd]
  change bad.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ r ∈ residues, T := by
      apply Finset.sum_le_sum
      intro r hr
      apply le_trans (Finset.card_le_card ?_) (hT r (Finset.mem_filter.mp hr).1)
      intro j hj
      obtain ⟨hjb, hjr⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjb).1, hjr⟩
    _ = residues.card * T := by simp
    _ ≤ _ := Nat.mul_le_mul_right T
      (dz_coprime_grid_exception_count M c hM hc u ε B hεB)

/-- A concrete multiplicity bound for a symmetric integer block. -/
theorem dz_interval_residue_count (P M r : ℤ) (hP : 0 ≤ P) (hM : 0 < M)
    (hr : r ∈ Finset.Ico (0 : ℤ) M) :
    ((Finset.Icc (-P) P).filter (fun j => j % M = r)).card ≤
      2 * (P / M).toNat + 3 := by
  classical
  let s := (Finset.Icc (-P) P).filter (fun j => j % M = r)
  let Q := P / M
  have hQ : 0 ≤ Q := Int.ediv_nonneg hP hM.le
  have hrem := Int.emod_nonneg P (ne_of_gt hM)
  have hrem' := Int.emod_lt_of_pos P hM
  have hdecomp := Int.emod_add_mul_ediv P M
  have hQP : M * Q ≤ P := by dsimp [Q]; nlinarith
  have hPQ : P < M * (Q + 1) := by dsimp [Q]; nlinarith
  have hmaps : (s : Set ℤ).MapsTo (fun j => j / M)
      (Finset.Icc (-Q - 1) (Q + 1)) := by
    intro j hj
    obtain ⟨hj, hjmod⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hj
    have hd := Int.emod_add_mul_ediv j M
    rw [hjmod] at hd
    obtain ⟨hr0, hrM⟩ := Finset.mem_Ico.mp hr
    apply Finset.mem_Icc.mpr
    constructor
    · change -Q - 1 ≤ j / M
      by_contra h
      have : j / M ≤ -Q - 2 := by omega
      nlinarith
    · change j / M ≤ Q + 1
      by_contra h
      have : Q + 2 ≤ j / M := by omega
      nlinarith
  have hinj : Set.InjOn (fun j : ℤ => j / M) (s : Set ℤ) := by
    intro j hj k hk he
    change j / M = k / M at he
    have hjmod := (Finset.mem_filter.mp hj).2
    have hkmod := (Finset.mem_filter.mp hk).2
    have hdj := Int.emod_add_mul_ediv j M
    have hdk := Int.emod_add_mul_ediv k M
    rw [hjmod, he] at hdj
    rw [hkmod] at hdk
    omega
  change s.card ≤ _
  have hb := Finset.card_le_card_of_injOn (fun j : ℤ => j / M) hmaps hinj
  rw [Int.card_Icc] at hb
  have he : (Q + 1 + 1 - (-Q - 1)).toNat = 2 * (P / M).toNat + 3 := by
    dsimp [Q] at *
    omega
  rwa [he] at hb

/-- The exceptional-point bound on an entire symmetric block, with no
residue-count premise left to discharge. -/
theorem dz_block_exception_count (P M c : ℤ) (hP : 0 ≤ P) (hM : 0 < M)
    (hc : IsCoprime c M) (u ε : ℝ) (B : ℕ) (hεB : ε * M ≤ B) :
    ((Finset.Icc (-P) P).filter
      (fun j : ℤ => distInt (u + (c : ℝ) * j / M) ≤ ε)).card ≤
        3 * (2 * B + 2) * (2 * (P / M).toNat + 3) := by
  exact dz_periodic_exception_count (Finset.Icc (-P) P) M c hM hc u ε B
    (2 * (P / M).toNat + 3) hεB
    (fun r hr => dz_interval_residue_count P M r hP hM hr)

/-- Replacement of a real slope by a rational slope on an arbitrary block.
Both the stability estimate and exceptional-point count are discharged. -/
theorem dz_rational_block_error (s : Finset ℤ) (P M c : ℤ)
    (hP : 0 ≤ P) (hM : 0 < M) (hc : IsCoprime c M)
    (u β ε L : ℝ) (B : ℕ) (hε : 0 ≤ ε) (hL : 0 < L)
    (hεB : ε * M ≤ B) (happrox : |β - (c : ℝ) / M| * P ≤ ε)
    (hsub : s ⊆ Finset.Icc (-P) P)
    (hsep : ∀ j ∈ s, L ≤ |(j : ℝ)|) :
    |∑ j ∈ s, (Int.fract (u + β * j) -
        Int.fract (u + (c : ℝ) * j / M)) / j| ≤
      (ε * s.card +
        ((3 * (2 * B + 2) * (2 * (P / M).toNat + 3) : ℕ) : ℝ)) / L := by
  classical
  have hh (j : ℤ) (hj : j ∈ s) : |(β - (c : ℝ) / M) * j| ≤ ε := by
    obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp (hsub hj)
    have hjP : |(j : ℝ)| ≤ P := by
      exact_mod_cast (abs_le.mpr ⟨hjl, hju⟩)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hjP (abs_nonneg _)).trans happrox
  have he := dz_block_error_count s
    (fun j => u + (c : ℝ) * j / M)
    (fun j => (β - (c : ℝ) / M) * j) ε L hε hL hsep hh
  have hf (j : ℤ) : u + (c : ℝ) * j / M + (β - (c : ℝ) / M) * j =
      u + β * j := by ring
  simp only [hf] at he
  apply he.trans
  apply div_le_div_of_nonneg_right _ hL.le
  apply add_le_add (le_refl _)
  have hcount := dz_block_exception_count P M c hP hM hc u ε B hεB
  have hsubset : s.filter (fun j : ℤ => distInt (u + (c : ℝ) * j / M) ≤ ε) ⊆
      (Finset.Icc (-P) P).filter
        (fun j : ℤ => distInt (u + (c : ℝ) * j / M) ≤ ε) := by
    intro j hj
    obtain ⟨hjs, hjbad⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hsub hjs, hjbad⟩
  exact_mod_cast (Finset.card_le_card hsubset).trans hcount

end HRTSym
end
end
