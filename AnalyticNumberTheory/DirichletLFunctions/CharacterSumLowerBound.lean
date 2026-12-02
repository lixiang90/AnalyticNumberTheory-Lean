import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixSpectrum
import AnalyticNumberTheory.DirichletLFunctions.PeriodicFourierEnergy

/-! # A lower bound for the maximum of an incomplete character sum

In the finite Parseval identity retain only the frequencies 1 and −1.
For q ≥ 3 these are distinct, and both prefix coefficients exceed the
same explicit multiple of q√q. At least one prefix must thus be large.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- One cumulative sum in a period of any primitive character modulo q ≥ 3 exceeds √q/(π√2). -/
theorem exists_large_characterPrefix (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ∃ a : ZMod q, Real.sqrt q/(Real.pi*Real.sqrt 2) < ‖cyclicPrefix (fun n => χ n) a‖ := by
  classical
  let : Fact (2 < q) := ⟨hq⟩
  let P := cyclicPrefix (fun n => χ n)
  let B := (q : ℝ)*Real.sqrt q/(2*Real.pi)
  let C := Real.sqrt q/(Real.pi*Real.sqrt 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₁ : B < ‖ZMod.dft P 1‖ := first_frequency_lt_norm_dft_characterPrefix (by omega) hχ (Or.inl rfl)
  have h₂ : B < ‖ZMod.dft P (-1)‖ := first_frequency_lt_norm_dft_characterPrefix (by omega) hχ (Or.inr rfl)
  have hpair : ‖ZMod.dft P 1‖^2 + ‖ZMod.dft P (-1)‖^2 ≤ (q : ℝ) * ∑ a, ‖P a‖^2 := by
    rw [← periodic_dft_parseval]
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({1,-1} : Finset (ZMod q)))
      (f := fun k : ZMod q => ‖ZMod.dft P k‖^2) (fun k _ _ => sq_nonneg _)
    simpa only [sum_pair (Ne.symm (ZMod.neg_one_ne_one (n := q)))] using h
  have he : 2*B^2 = (q : ℝ)*((q : ℝ)*C^2) := by
    dsimp only [B, C]
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  by_contra! hbound
  have hu : (∑ a : ZMod q, ‖P a‖^2) ≤ (q : ℝ)*C^2 := by
    calc
      _ ≤ ∑ _a : ZMod q, C^2 := sum_le_sum (fun a _ => (sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound a))
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  have hlo : 2*B^2 < (q : ℝ)*∑ a, ‖P a‖^2 := by
    have hlt := add_lt_add ((sq_lt_sq₀ hB (norm_nonneg _)).mpr h₁) ((sq_lt_sq₀ hB (norm_nonneg _)).mpr h₂)
    simpa only [two_mul] using hlt.trans_le hpair
  rw [he] at hlo
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q))) hlo

/-- There is an integer endpoint N in [1,q) for which the usual sum from 1 to N has modulus
strictly larger than √q/(π√2). -/
theorem exists_large_initial_character_sum (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ∃ N ∈ Ico 1 q, Real.sqrt q/(Real.pi*Real.sqrt 2) < ‖∑ n ∈ Icc 1 N, χ n‖ := by
  let : Fact (1 < q) := ⟨by omega⟩
  obtain ⟨a, ha⟩ := exists_large_characterPrefix hq hχ
  have hpos : 0 < Real.sqrt q/(Real.pi*Real.sqrt 2) := by positivity
  have hv : 0 < a.val := by
    by_contra! hz
    have hzero : a.val = 0 := by omega
    simp [cyclicPrefix, hzero] at ha
    linarith
  have hI : (range a.val).erase 0 = Icc 1 (a.val-1) := by
    ext n
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  have he : (∑ n ∈ Icc 1 (a.val-1), χ n) = cyclicPrefix (fun n => χ n) a := by
    rw [← hI, sum_erase_eq_sub (mem_range.mpr hv), Nat.cast_zero, MulChar.map_zero, sub_zero]
    rfl
  rw [← he] at ha
  have hl : 1 ≤ a.val-1 := by
    by_contra! h
    have hz : a.val-1 = 0 := by omega
    simp [hz] at ha
    linarith
  exact ⟨a.val-1, mem_Ico.mpr ⟨hl, by have := a.val_lt; omega⟩, ha⟩

end AnalyticNumberTheory.DirichletLFunctions
