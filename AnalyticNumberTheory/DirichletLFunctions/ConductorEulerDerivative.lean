import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion
import AnalyticNumberTheory.PrimeDistribution.PrimeDivisorLogWeights

/-! # The double-logarithmic cost of removing imprimitive Euler factors -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- In the closed half-plane Re(s)≥1 a local Euler factor never vanishes and
its contribution to the logarithmic derivative has norm at most log(p)/(p−1). -/
theorem norm_levelEuler_log_term_le {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 1≤s.re) :
    1-ψ p*(p:ℂ)^(-s)≠0 ∧
      ‖(ψ p*Complex.log (p:ℂ)*(p:ℂ)^(-s))/(1-ψ p*(p:ℂ)^(-s))‖≤Real.log p/(p-1:ℝ) := by
  let v := ψ p*(p:ℂ)^(-s)
  have hp₁ : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℝ)<p := by linarith
  have hw : ‖v‖≤1/(p:ℝ) := by
    rw [show ‖v‖=‖ψ p‖*‖(p:ℂ)^(-s)‖ from norm_mul ..]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_char_le_one ψ (p:ZMod r))).trans ?_
    rw [norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,Real.rpow_neg hp₀.le,←one_div]
    apply one_div_le_one_div_of_le hp₀
    simpa using Real.rpow_le_rpow_of_exponent_le hp₁.le hs
  have hden := norm_sub_norm_le (1:ℂ) v
  rw [norm_one] at hden
  have hsmall : 1/(p:ℝ)<1 := (div_lt_one hp₀).mpr hp₁
  have hlow : 1-1/(p:ℝ)≤‖1-v‖ := by linarith
  have hlog : 0≤Real.log p := Real.log_nonneg hp₁.le
  have hlog' : Complex.log (p:ℂ)=((Real.log p:ℝ):ℂ) := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_log hp₀.le]
  refine ⟨norm_pos_iff.mp (by change 0<‖1-v‖; linarith),?_⟩
  rw [show ψ p*Complex.log (p:ℂ)*(p:ℂ)^(-s)=Complex.log (p:ℂ)*v by dsimp only [v]; ring,
    norm_div,norm_mul,hlog',Complex.norm_real,Real.norm_of_nonneg hlog]
  change Real.log p*‖v‖/‖1-v‖≤_
  calc
    _ ≤ (Real.log p*(1/(p:ℝ)))/(1-1/(p:ℝ)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw hlog) (by linarith) hlow
    _ = _ := by field_simp [hp₀.ne',(sub_pos.mpr hp₁).ne']

/-- The finite collection of discarded local terms bounds the difference
between any character's logarithmic derivative and the primitive one. -/
theorem norm_logDeriv_sub_primitive_le_localEuler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hs : 1≤s.re) (hn : χ≠1 ∨ s≠1) :
    ‖logDeriv χ.LFunction s-logDeriv χ.primitiveCharacter.LFunction s‖≤
      ∑ p∈q.primeFactors, Real.log p/(p-1:ℝ) := by
  have hp : χ.primitiveCharacter≠1 ∨ s≠1 := hn.imp_left fun h h' => h (by
    have e := χ.changeLevel_primitiveCharacter
    rw [h',DirichletCharacter.changeLevel_one] at e
    exact e.symm)
  have hloc (p : ℕ) (h : p∈q.primeFactors) := norm_levelEuler_log_term_le χ.primitiveCharacter (Nat.prime_of_mem_primeFactors h) hs
  have he := logDeriv_LFunction_eq_primitive_add_euler χ hn (χ.primitiveCharacter.LFunction_ne_zero_of_one_le_re hp hs)
    (fun p h => (hloc p h).1)
  rw [logDeriv_apply,logDeriv_apply,he,add_sub_cancel_left]
  exact (norm_sum_le ..).trans (sum_le_sum fun p h => (hloc p h).2)

/-- Passing to the inducing primitive character costs O(log log(q+2)), uniformly
over the closed half-plane, with the Mertens constant displayed. -/
theorem norm_logDeriv_sub_primitive_le_loglog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hs : 1≤s.re) (hn : χ≠1 ∨ s≠1) :
    ‖logDeriv χ.LFunction s-logDeriv χ.primitiveCharacter.LFunction s‖≤
      2*(Real.log (Real.log ((q:ℝ)+2))+mertensOneBound+1) :=
  (norm_logDeriv_sub_primitive_le_localEuler χ hs hn).trans (sum_log_div_prime_sub_one_le_loglog q)

end AnalyticNumberTheory.DirichletLFunctions
