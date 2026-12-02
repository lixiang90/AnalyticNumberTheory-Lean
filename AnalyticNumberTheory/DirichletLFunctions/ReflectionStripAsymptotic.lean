import AnalyticNumberTheory.AnalyticTools.Gamma.ReflectedStripAsymptotic
import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion

/-! # Exact leading magnitude of the primitive reflection factor

On every fixed strip the logarithmic error is uniform in both parity
and modulus. The estimate holds also at zeros of the L-functions.
-/

noncomputable section

open Real Complex Set
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The leading magnitude of a primitive reflection factor is (q|t|/(2π))^(1/2−σ), with logarithmic error O(1/|t|). -/
theorem primitiveLFunction_reflection_log_error (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ {s : ℂ}, s.re ∈ Icc a b → 2 ≤ |s.im| → ∃ r : ℝ,
        ‖χ.LFunction s‖ =
          ((q : ℝ)*|s.im|/(2*Real.pi))^(1/2-s.re)*Real.exp r*‖(star χ).LFunction (1-s)‖ ∧
        |r| ≤ C/|s.im| := by
  obtain ⟨C,hC,H⟩ := reflectedGammaReal_log_error a b
  refine ⟨C, hC, ?_⟩
  intro q _ χ hp s hσ ht
  have hi : s.im ≠ 0 := fun h => by norm_num [h] at ht
  have hs : s ≠ 0 := fun h => hi (by simp [h])
  have hw : 1-s ≠ 0 := fun h => hi (by simpa using congrArg Complex.im h)
  have hG : DirichletCharacter.gammaFactor (star χ) (1-s) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (gammaFactor_eq_zero_iff (star χ) (1-s)).mp h
    apply hi
    simpa [Complex.mul_im] using congrArg Complex.im hn
  have he := LFunction_one_sub_primitive hp (s := 1-s) (Or.inl (by simpa using hs)) (Or.inl hw) hG
  rw [sub_sub_cancel] at he
  obtain ⟨r,hr,er⟩ := H hσ ht (parityExp χ) (parityExp_le_one χ)
  refine ⟨r, ?_, er⟩
  rw [he, norm_mul, norm_mul, norm_mul, norm_div, norm_rootNumber_primitive hp, mul_one,
    gammaFactor_eq_Gammaℝ, gammaFactor_eq_Gammaℝ, parityExp_star, hr,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
  have hre : (1-s-1/2).re = 1/2-s.re := by simp; ring
  rw [hre, show (q : ℝ)*|s.im|/(2*Real.pi) = (q : ℝ)*(|s.im|/(2*Real.pi)) by ring,
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  ring

/-- Two-sided comparison with the reflected L-value, uniformly over all primitive characters and both signs of height. -/
theorem primitiveLFunction_reflection_norm_bounds (a b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ {s : ℂ}, s.re ∈ Icc a b → 2 ≤ |s.im| →
      let P := ((q : ℝ)*|s.im|/(2*Real.pi))^(1/2-s.re)
      K⁻¹ * P * ‖(star χ).LFunction (1-s)‖ ≤ ‖χ.LFunction s‖ ∧
        ‖χ.LFunction s‖ ≤ K * P * ‖(star χ).LFunction (1-s)‖ := by
  obtain ⟨C,hC,H⟩ := primitiveLFunction_reflection_log_error a b
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  intro q _ χ hp s hσ ht P
  obtain ⟨r,hr,er⟩ := H hp hσ ht
  have h := abs_le.mp (er.trans (div_le_self hC.le (by linarith)))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  rw [hr, mul_comm P (Real.exp r)]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hP
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr h.1
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h.2) hP)
      (norm_nonneg _)

end AnalyticNumberTheory.DirichletLFunctions
