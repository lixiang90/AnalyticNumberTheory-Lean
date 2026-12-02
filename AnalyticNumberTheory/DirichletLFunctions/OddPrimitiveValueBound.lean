import AnalyticNumberTheory.DirichletLFunctions.TwelfthCharacterValues

/-! # Arithmetic lower bounds for odd real primitive characters -/

noncomputable section

open Complex Real Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For an odd real primitive character, 24 times the square root of its
level times L(1,χ) is a strictly positive integer multiple of π. -/
theorem odd_real_primitive_value_quantized (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∃ n : ℕ, 0 < n ∧ 24 * Real.sqrt q * (χ.LFunction 1).re = Real.pi * n := by
  obtain ⟨n,hn,H⟩ := odd_real_primitive_twelfth_quantization hr hp ho
  refine ⟨2*n,by omega,?_⟩
  push_cast
  linear_combination 2*H

/-- A primitive odd real character has L(1,χ) ≥ π/(24√q), with no logarithmic loss. -/
theorem odd_real_primitive_value_lower_bound (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd) :
    Real.pi/(24 * Real.sqrt q) ≤ (χ.LFunction 1).re := by
  obtain ⟨n,hn,H⟩ := odd_real_primitive_value_quantized hr hp ho
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [div_le_iff₀ (by positivity), mul_comm _ (24*Real.sqrt q), H]
  exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hn)

/-- Every real zero of an odd real primitive character has a fully effective
distance of at least π/(1728√q log²(q+2)) below one. -/
theorem odd_real_primitive_zero_gap (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd)
    {β : ℝ} (hz : χ.LFunction (β:ℂ) = 0) :
    Real.pi/(1728*Real.sqrt q*(Real.log ((q:ℝ)+2))^2) ≤ 1-β := by
  have hn : χ ≠ 1 := by rintro rfl; exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one,ho⟩
  have h := real_zero_gap_of_value_lower_bound hn hz
    ((odd_real_primitive_value_lower_bound hr hp ho).trans (Complex.re_le_norm _))
  convert h using 1
  ring

end AnalyticNumberTheory.DirichletLFunctions
