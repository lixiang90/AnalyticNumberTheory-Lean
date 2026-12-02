import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import AnalyticNumberTheory.DirichletLFunctions.GaussSums
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Fourier coefficients of incomplete character sums

At unit frequencies a primitive character has Gauss sum of modulus √q.
The Fourier coefficients of its cumulative sum consequently have size
√q divided by a chord. The first two frequencies give explicit strict
lower bounds.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools
open scoped ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The Fourier transform of a multiplicative character is its Gauss sum at the negative frequency. -/
theorem dft_character_eq_gaussSum (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ZMod.dft (fun a => χ a) k = gaussSum χ (-k) := by
  have he : gaussSum χ (-k) = ∑ a : ZMod q, χ a * ZMod.stdAddChar ((-k)*a) := rfl
  simp only [ZMod.dft_apply, he, smul_eq_mul, neg_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_comm a k, mul_comm (χ a)]

/-- The modulus of a Fourier coefficient of a primitive character prefix times its chord is √q
at every unit frequency. -/
theorem norm_dft_characterPrefix_mul_chord (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {k : ZMod q} (hk : IsUnit k) :
    ‖ZMod.dft (cyclicPrefix (fun a => χ a)) k‖ * ‖1-ZMod.stdAddChar k‖ = Real.sqrt q := by
  have hn : χ ≠ 1 := by
    intro he
    have h := hχ
    rw [DirichletCharacter.IsPrimitive, he, DirichletCharacter.conductor_one] at h
    omega
  have hz : (∑ n ∈ range q, χ n) = 0 := by simp [sum_range_eq, hn]
  have h := congrArg norm (dft_cyclicPrefix_mul (fun a => χ a) hz k)
  rw [norm_mul, dft_character_eq_gaussSum, norm_gaussSum_of_isPrimitive hχ, ite_eq_left hk.neg] at h
  simpa only [norm_sub_rev (ZMod.stdAddChar k) 1, mul_comm] using h

/-- At frequency 1 or −1, the Fourier coefficient of the prefix exceeds q√q/(2π) in modulus. -/
theorem first_frequency_lt_norm_dft_characterPrefix (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {k : ZMod q} (hk : k = 1 ∨ k = -1) :
    (q : ℝ)*Real.sqrt q/(2*Real.pi) < ‖ZMod.dft (cyclicPrefix (fun a => χ a)) k‖ := by
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hu : IsUnit k := by rcases hk with rfl | rfl <;> simp
  have h := norm_dft_characterPrefix_mul_chord hq hχ hu
  have hch : ‖1-ZMod.stdAddChar k‖ = 2*Real.sin (Real.pi / q) := by
    have hp : ‖1-ZMod.stdAddChar (1 : ZMod q)‖ = 2*Real.sin (Real.pi/q) := by
      simpa only [Nat.cast_one, mul_one] using norm_one_sub_stdAddChar_nat (q := q) (n := 1) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rcases hk with rfl | rfl
    · exact hp
    · have he : ZMod.stdAddChar (-1 : ZMod q) = conj (ZMod.stdAddChar (1 : ZMod q)) := by
        rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      rw [he, show (1 : ℂ)-conj (ZMod.stdAddChar (1 : ZMod q)) = conj (1-ZMod.stdAddChar (1 : ZMod q)) by simp, Complex.norm_conj]
      exact hp
  have hD : 0 < ‖ZMod.dft (cyclicPrefix (fun a => χ a)) k‖ := by
    by_contra! hD
    rw [le_antisymm hD (norm_nonneg _), zero_mul] at h
    exact (Real.sqrt_pos.mpr hq₀).ne' h.symm
  have hsin : ‖1-ZMod.stdAddChar k‖ < 2*Real.pi/q := by
    rw [hch, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (Real.sin_lt (div_pos Real.pi_pos hq₀)) (by norm_num)
  have hstrict := mul_lt_mul_of_pos_left hsin hD
  rw [h] at hstrict
  calc
    _ = Real.sqrt q / (2*Real.pi/q) := by field_simp
    _ < _ := (div_lt_iff₀ (by positivity)).mpr hstrict

end AnalyticNumberTheory.DirichletLFunctions
