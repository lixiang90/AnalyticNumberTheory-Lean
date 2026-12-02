import AnalyticNumberTheory.DirichletLFunctions.ZeroReciprocalDivergence
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CenteredPoles

/-! # A normalized Hadamard product over all primitive character zeros -/

noncomputable section

open Complex Filter Set
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

/-- A locally finite enumeration of the nontrivial zeros of a primitive L-function,
repeating each zero according to its analytic multiplicity in the completed function. -/
structure PrimitiveZeroEnumeration {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) where
  /-- The zeros listed with repetitions. -/
  zero : ℕ → ℂ
  /-- Every term is a zero in the open critical strip. -/
  mem_strip : ∀ n, zero n ∈ CriticalStripZerosL χ
  /-- Only finitely many indices occur in any bounded disk. -/
  finite_norm_le : ∀ R : ℝ, {n | ‖zero n‖ ≤ R}.Finite
  /-- Each nonzero point is repeated exactly as often as its analytic order. -/
  count_fiber : ∀ ρ : ℂ, ρ ≠ 0 →
    {n | zero n = ρ}.ncard = analyticOrderNatAt χ.completedLFunction ρ

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- No term in the enumeration is zero. -/
theorem PrimitiveZeroEnumeration.zero_ne_zero (Z : PrimitiveZeroEnumeration χ) (n : ℕ) : Z.zero n ≠ 0 := by
  intro h
  have hr := (Z.mem_strip n).1
  simp [h] at hr

/-- The inverse-radius series is absolutely summable at every exponent strictly greater than one. -/
theorem PrimitiveZeroEnumeration.summable_inv_rpow (Z : PrimitiveZeroEnumeration χ)
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) {p : ℝ} (h : 1 < p) :
    Summable (fun n => ‖Z.zero n‖^(-p)) :=
  summable_norm_rpow_neg_of_enumeration (differentiable_completedLFunction_of_ne_one (isPrimitive_ne_one hp hq))
    zero_le_one (entireOrderLe_completedLFunction_one hp hq)
    (completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (by simp)) h Z.zero_ne_zero Z.finite_norm_le Z.count_fiber

/-- A primitive completed L-function has an infinite genus-one product normalized by its
value and its logarithmic derivative at zero. The partial fractions include the center itself. -/
theorem exists_normalized_primitiveLFunction_hadamard (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ Z : PrimitiveZeroEnumeration χ,
      (∀ s : ℂ, χ.completedLFunction s = χ.completedLFunction 0 *
        Complex.exp (logDeriv χ.completedLFunction 0*s) * canonicalProduct Z.zero 1 s) ∧
      ∀ s : ℂ, χ.completedLFunction s ≠ 0 →
        logDeriv χ.completedLFunction s = logDeriv χ.completedLFunction 0 + ∑' n, centeredPole (Z.zero n) s := by
  classical
  let F := χ.completedLFunction
  have hF0 : F 0 ≠ 0 := completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (by simp)
  have hd := differentiable_completedLFunction_of_ne_one (isPrimitive_ne_one hp hq)
  rcases hadamard_logDeriv_completedLFunction hp hq with
    ⟨zs,_,_,_,hcount,_,_⟩ | ⟨a,A,B,hmem,hfin,hcount,hsum,hform,hld⟩
  · exfalso
    apply infinite_criticalStripZerosL χ
    apply (List.finite_toSet zs).subset
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := by intro h; have hh := hρ.1; simp [h] at hh
    have hz := (completedLFunction_eq_zero_iff_criticalStrip hp hq ρ).mpr hρ
    have ho := (hd.analyticAt ρ).analyticOrderAt_ne_zero.mpr hz
    have htop := analyticOrderAt_ne_top_of_differentiable_ne_zero hd
      (fun h => hF0 (by simpa [F] using congrFun h 0)) ρ
    apply List.count_pos_iff.mp
    rw [hcount ρ hρ0]
    apply Nat.pos_of_ne_zero
    intro he
    have hh := Nat.cast_analyticOrderNatAt htop
    rw [he,ENat.natCast_zero] at hh
    exact ho hh.symm
  · let Z : PrimitiveZeroEnumeration χ := ⟨a,hmem,hfin,hcount⟩
    have ha : ∀ n, a n ≠ 0 := Z.zero_ne_zero
    have hS : Summable (fun n => ‖a n‖^(-((1+1:ℕ):ℝ))) := by simpa using hsum
    have hprod : canonicalProduct a 1 0 = 1 := by simp [canonicalProduct,weierstrassPrimaryFactor_at_zero]
    have hder : deriv (canonicalProduct a 1) 0 = 0 := by
      have hh := deriv_canonicalProduct_div_eq_tsum ha hS (z := 0) (fun n => (ha n).symm)
      simpa [hprod,one_div] using hh
    have hA : Complex.exp A = F 0 := by simpa [F,hprod] using (hform 0).symm
    have hform' (s : ℂ) : F s = F 0*Complex.exp (B*s)*canonicalProduct a 1 s := by
      rw [show F s= _ from hform s,Complex.exp_add,hA]
    have h0der : HasDerivAt F (F 0*B) 0 := by
      have hE := ((hasDerivAt_id (0:ℂ)).const_mul B).cexp
      have hP := (differentiable_canonicalProduct ha hS 0).hasDerivAt
      have hM := (hE.const_mul (F 0)).mul hP
      change HasDerivAt (fun z : ℂ => F 0*Complex.exp (B*z)*canonicalProduct a 1 z) _ 0 at hM
      rw [show F = (fun z : ℂ => F 0*Complex.exp (B*z)*canonicalProduct a 1 z) from funext hform']
      simpa only [id_eq,mul_zero,Complex.exp_zero,mul_one,one_mul,hprod,hder,mul_zero,add_zero] using hM
    have hB : logDeriv F 0 = B := by rw [logDeriv_apply,h0der.deriv]; field_simp [hF0]
    refine ⟨Z,fun s => ?_,fun s hs => ?_⟩
    · change F s = F 0*Complex.exp (logDeriv F 0*s)*canonicalProduct a 1 s
      rw [hB]; exact hform' s
    · change logDeriv F s=logDeriv F 0+∑' n, centeredPole (a n) s
      by_cases hz : s=0
      · subst s; simp [centeredPole]
      have hn (n : ℕ) : s ≠ a n := by
        intro he; apply hs; rw [he]; exact (completedLFunction_eq_zero_iff_criticalStrip hp hq _).mpr (hmem n)
      rw [hB,logDeriv_apply]
      exact (hld s hz hs).trans (congrArg (B+·) (tsum_congr fun n => (centeredPole_eq (ha n) (hn n)).symm))

end AnalyticNumberTheory.DirichletLFunctions
