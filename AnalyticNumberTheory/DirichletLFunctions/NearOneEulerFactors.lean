import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Missing Euler factors in a strip of variable width -/

noncomputable section

open Complex Real Finset
namespace AnalyticNumberTheory.DirichletLFunctions

/-- Expanding a squarefree Euler product over divisors bounds it by the
ordinary harmonic sum up to the level. -/
theorem prod_one_add_inv_primeFactors_le {q : ℕ} (hq : 0<q) :
    (∏ p∈q.primeFactors, (1+(p:ℝ)⁻¹)) ≤ 1+Real.log q := by
  let W := ∏ p∈q.primeFactors,p
  let ν : ArithmeticFunction ℝ := ⟨fun d : ℕ => (d:ℝ)⁻¹,by simp⟩
  have hν : ν.IsMultiplicative := by
    constructor
    · simp [ν]
    · intro a b _; simp [ν,Nat.cast_mul] <;> ring
  have hprod := hν.prodPrimeFactors_one_add_of_squarefree (Nat.squarefree_prod_primeFactors q)
  have hpr : W.primeFactors=q.primeFactors := Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  change (∏ p∈W.primeFactors,(1+ν p))=∑ d∈W.divisors,ν d at hprod
  rw [hpr] at hprod
  have hset : W.divisors ⊆ Icc 1 q := fun d hd => by
    have h := Nat.mem_divisors.mp hd
    have hdq := h.1.trans (Nat.prod_primeFactors_dvd q)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdq hq,Nat.le_of_dvd hq hdq⟩
  calc
    _ = ∑ d∈W.divisors,(d:ℝ)⁻¹ := hprod
    _ ≤ ∑ d∈Icc 1 q,(d:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hset (fun _ _ _ => by positivity)
    _ ≤ _ := by simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log q

/-- Near the line one a change of level has cost at most qʳ(1+log q),
uniformly in the ordinate and the inducing character. -/
theorem norm_LFunction_changeLevel_near_one {d q : ℕ} [NeZero d] [NeZero q] (hdq : d∣q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} {r : ℝ} (hr : 0≤r) (hs : 1-r≤s.re) (hne : χ≠1 ∨ s≠1) :
    ‖(χ.changeLevel hdq).LFunction s‖ ≤ ‖χ.LFunction s‖*((q:ℝ)^r*(1+Real.log q)) := by
  rw [LFunction_changeLevel_eq hdq χ hne,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  have hlocal (p : ℕ) (hp : p∈q.primeFactors) :
      ‖1-χ p*(p:ℂ)^(-s)‖ ≤ (p:ℝ)^r*(1+(p:ℝ)⁻¹) := by
    have hpos : (0:ℝ)<p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have h₁ : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hpow := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hs] : -s.re≤r+(-1))
    rw [Real.rpow_add hpos,Real.rpow_neg_one] at hpow
    calc
      _ ≤ ‖(1:ℂ)‖+‖χ p*(p:ℂ)^(-s)‖ := norm_sub_le _ _
      _ ≤ 1+(p:ℝ)^r*(p:ℝ)⁻¹ := by
        rw [norm_one,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.prime_of_mem_primeFactors hp).pos,Complex.neg_re]
        exact add_le_add_right ((mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hpos.le _)).trans (by simpa using hpow)) _
      _ ≤ _ := by rw [mul_add,mul_one]; linarith only [Real.one_le_rpow h₁ hr]
  have hw : (∏ p∈q.primeFactors,(p:ℝ))≤q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  calc
    _ ≤ ∏ p∈q.primeFactors,((p:ℝ)^r*(1+(p:ℝ)⁻¹)) := prod_le_prod₀ (fun _ _ => norm_nonneg _) hlocal
    _ = (∏ p∈q.primeFactors,(p:ℝ))^r*∏ p∈q.primeFactors,(1+(p:ℝ)⁻¹) := by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg p)]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (prod_nonneg (fun p _ => Nat.cast_nonneg p)) hw hr)
      (prod_one_add_inv_primeFactors_le (NeZero.pos q)) (prod_nonneg (fun _ _ => by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg q) _)

end AnalyticNumberTheory.DirichletLFunctions
