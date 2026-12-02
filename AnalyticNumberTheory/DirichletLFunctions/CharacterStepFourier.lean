import AnalyticNumberTheory.AnalyticTools.PeriodicStepFourier
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMean
import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixSpectrum

/-! # Fourier coefficients of the character-sum step function

Its zero coefficient is its integral mean. At every nonzero integer
frequency, including a multiple of the modulus, integration over the
mesh and the cyclic difference identity give a Gauss sum divided by 2πin.
-/

noncomputable section

open Complex AddCircle Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- The constant Fourier coefficient is the mean of the character partial sums. -/
theorem fourierCoeffOn_characterSummatoryStep_zero (χ : DirichletCharacter ℂ q) :
    fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) 0 = characterPrefixMean χ := by
  rw [fourierCoeffOn_unit_eq_cexp, characterPrefixMean]
  simp

variable [NeZero q]

/-- The nonzero Fourier coefficient of a nonprincipal character's step function is
G(χ,−n)/(2πin). -/
theorem fourierCoeffOn_characterSummatoryStep {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) n =
      gaussSum χ (-(n : ZMod q)) / (2*(Real.pi : ℂ)*I*n) := by
  let P := cyclicPrefix (fun a => χ a)
  let k := (n : ZMod q)
  have he : characterSummatoryStep χ = residueStep (fun a => P (a+1)) := by
    unfold characterSummatoryStep
    exact congrArg residueStep (funext (characterSum_Icc_eq_cyclicPrefix_next hχ))
  have hz : (∑ a ∈ range q, χ a) = 0 := by simp [sum_range_eq, hχ]
  have hd := dft_cyclicPrefix_mul (fun a => χ a) hz k
  change (ZMod.stdAddChar k-1)*ZMod.dft P k = _ at hd
  rw [dft_character_eq_gaussSum] at hd
  have hinv : ZMod.stdAddChar (-k) * ZMod.stdAddChar k = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hprod : (ZMod.stdAddChar (-k)-1) * ZMod.dft (fun a => P (a+1)) k = -gaussSum χ (-k) := by
    rw [dft_translate_one]
    calc
      _ = (ZMod.stdAddChar (-k)*ZMod.stdAddChar k - ZMod.stdAddChar k) * ZMod.dft P k := by ring
      _ = -((ZMod.stdAddChar k-1)*ZMod.dft P k) := by rw [hinv]; ring
      _ = _ := congrArg Neg.neg hd
  rw [he, fourierCoeffOn_residueStep _ hn]
  change (ZMod.stdAddChar (-k)-1) / (-(2*(Real.pi : ℂ)*I*n)) * ZMod.dft (fun a => P (a+1)) k = _
  calc
    _ = -((ZMod.stdAddChar (-k)-1)*ZMod.dft (fun a => P (a+1)) k)/(2*(Real.pi : ℂ)*I*n) := by ring
    _ = _ := by rw [hprod, neg_neg]

/-- At primitive level the nonzero coefficient has phase given by χ at −n and the first Gauss sum. -/
theorem fourierCoeffOn_characterSummatoryStep_of_primitive (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) n =
      star (χ (-(n : ZMod q))) * gaussSum χ 1 / (2*(Real.pi : ℂ)*I*n) := by
  have hne : χ ≠ 1 := by
    intro h
    have hc := hχ
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hc
    omega
  rw [fourierCoeffOn_characterSummatoryStep hne hn, gaussSum_eq_star_mul_of_isPrimitive hχ]

end AnalyticNumberTheory.DirichletLFunctions
