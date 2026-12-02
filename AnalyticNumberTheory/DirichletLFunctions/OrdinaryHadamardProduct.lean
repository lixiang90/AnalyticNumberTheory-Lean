import AnalyticNumberTheory.DirichletLFunctions.ConductorCompletion

/-! # The Hadamard product of the ordinary Dirichlet L-function -/

noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Recover the ordinary L-function from the conductor-normalized completion. The
reciprocal gamma factor makes the identity valid at every trivial zero as well. -/
theorem LFunction_eq_exp_mul_characterXi_mul_invGamma (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    let z := (s+(parityExp χ:ℂ))/2
    χ.LFunction s = Complex.exp (((Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z)*
      characterXi χ s*(Complex.Gamma z)⁻¹ := by
  intro z
  have hq0 : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hp0 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hπ : Complex.log (Real.pi:ℂ)=(Real.log Real.pi:ℂ) := (Complex.ofReal_log Real.pi_pos.le).symm
  have hqlog : Complex.log (q:ℂ)=(Real.log (q:ℝ):ℂ) := (Complex.ofReal_log (Nat.cast_nonneg q)).symm
  have heav : Complex.exp (((Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z)*
      Complex.exp ((Real.log (q:ℝ):ℂ)*z) = Complex.exp ((Real.log Real.pi:ℂ)*z) := by
    rw [←Complex.exp_add]; congr 1; ring
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inr (by omega)),gammaFactor_eq_pi_mul_Gamma,
    characterXi,show -(s+(parityExp χ:ℂ))/2 = -z by dsimp [z]; ring,
    Complex.cpow_def_of_ne_zero hp0,Complex.cpow_def_of_ne_zero hq0,hπ,hqlog]
  change χ.completedLFunction s/(Complex.exp ((Real.log Real.pi:ℂ)*(-z))*Complex.Gamma z) =
    Complex.exp (((Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z)*
      (Complex.exp ((Real.log (q:ℝ):ℂ)*z)*χ.completedLFunction s)*(Complex.Gamma z)⁻¹
  rw [←mul_assoc _ _ (χ.completedLFunction s),heav,mul_neg,Complex.exp_neg,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- A single product displays the trivial and nontrivial zeros of the ordinary
primitive L-function, with the linear exponential expressed using its completion at zero. -/
theorem exists_LFunction_hadamard_with_trivial_zeros (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ Z : PrimitiveZeroEnumeration χ, ∀ s : ℂ,
      let z := (s+(parityExp χ:ℂ))/2
      χ.LFunction s = z*characterXi χ 0*
        Complex.exp (((Real.eulerMascheroniConstant:ℂ)+(Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z+
          logDeriv (characterXi χ) 0*s)*
        (∏' n : ℕ, weierstrassFactor z n)*canonicalProduct Z.zero 1 s := by
  obtain ⟨Z,H,_⟩ := exists_characterXi_hadamard hp hq
  refine ⟨Z,?_⟩
  intro s z
  have hG : (Complex.Gamma z)⁻¹ =
      z*Complex.exp ((Real.eulerMascheroniConstant:ℂ)*z)*(∏' n, weierstrassFactor z n) :=
    inv_gamma_eq_weierstrass_tprod z
  have h := LFunction_eq_exp_mul_characterXi_mul_invGamma hq χ s
  change χ.LFunction s = Complex.exp (((Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z)*
    characterXi χ s*(Complex.Gamma z)⁻¹ at h
  rw [h,H s,hG,show ((Real.eulerMascheroniConstant:ℂ)+(Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z+
    logDeriv (characterXi χ) 0*s = (((Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))*z+
    logDeriv (characterXi χ) 0*s)+(Real.eulerMascheroniConstant:ℂ)*z by ring,
    Complex.exp_add,Complex.exp_add]
  ring

end AnalyticNumberTheory.DirichletLFunctions
