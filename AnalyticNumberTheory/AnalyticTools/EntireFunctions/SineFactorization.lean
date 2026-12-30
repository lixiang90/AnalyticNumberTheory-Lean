import AnalyticNumberTheory.AnalyticTools.EntireFunctions.OddFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SineZeros
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SymmetricProduct

/-! # The sine product by Hadamard factorization and odd symmetry -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- An odd entire function of order at most one, with nonzero derivative at
zero, has a quadratic product over one representative of each opposite pair. -/
theorem EnumeratesNonzeroZeros.odd_quadratic_product {f : ℂ → ℂ} {a : ℕ → ℂ} {d : ℂ}
    (ha : EnumeratesNonzeroZeros f a) (hf : EntireOrderLe f 1)
    (ho : ∀ z, f (-z) = -f z) (hd : HasDerivAt f d 0) (hne : d ≠ 0)
    (hop : ∀ n, a (2*n+1) = -a (2*n)) (z : ℂ) :
    f z = z * d * ∏' n : ℕ, (1 - z^2 / (a (2*n))^2) := by
  have hn : f ≠ 0 := by
    rintro rfl
    exact hne (hd.unique (hasDerivAt_const (0:ℂ) (0:ℂ)))
  have hfin := hf.hasFiniteOrder zero_le_one
  have hf' := ha.finiteExponent hfin hn
  have hs := summable_canonicalGenus ha.ne_zero hf'
  have hp : canonicalGenus a ≤ 1 := by
    exact_mod_cast (convergenceExponent_mem_genus_Icc ha.ne_zero hf').1.trans
      ((ha.exponent_le_order hfin hn).trans (exactOrder_le zero_le_one hf))
  rw [ha.odd_factorization hf ho hd hne
    (canonicalProduct_even_of_opposite_pairs ha.ne_zero hs hop),
    canonicalProduct_of_opposite_pairs ha.ne_zero hs hop,
    show canonicalGenus a / 2 = 0 by omega]
  simp only [canonicalProduct,weierstrassPrimaryFactor_zero]

private theorem sineZero_opposite (n : ℕ) : sineZero (2*n+1) = -sineZero (2*n) := by
  rw [(sineZero_pair n).1,(sineZero_pair n).2]

/-- In the minimal Hadamard factorization of sine the exponential is identically one. -/
theorem sin_eq_mul_canonicalProduct (z : ℂ) : sin z = z * canonicalProduct sineZero 1 z := by
  have hs := summable_canonicalGenus sineZero_enumerates.ne_zero
    ⟨2,zero_lt_two,(summable_sineZero_iff 2).mpr one_lt_two⟩
  simpa only [cos_zero, mul_one, canonicalGenus_sineZero] using
    sineZero_enumerates.odd_factorization entireFiniteType_sin.entireOrderLe sin_neg
      (hasDerivAt_sin 0) (by simp)
      (canonicalProduct_even_of_opposite_pairs sineZero_enumerates.ne_zero hs sineZero_opposite) z

/-- The sine product obtained solely from order, zeros, symmetry and the derivative at zero. -/
theorem sin_eq_tprod_of_hadamard (z : ℂ) :
    sin z = z * ∏' n : ℕ, (1 - z^2 / (((n:ℂ)+1)^2 * (Real.pi:ℂ)^2)) := by
  have h := sineZero_enumerates.odd_quadratic_product entireFiniteType_sin.entireOrderLe
    sin_neg (hasDerivAt_sin 0) (by simp) sineZero_opposite z
  simpa only [cos_zero,mul_one,fun n => (sineZero_pair n).1,mul_pow,Nat.cast_add_one] using h

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
