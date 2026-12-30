import AnalyticNumberTheory.DirichletSeries.UniformEulerProducts
import AnalyticNumberTheory.DirichletSeries.LocalAbsoluteConvergence
import AnalyticNumberTheory.DirichletSeries.LocalEulerZeros

/-! # Uniform Euler products for completely multiplicative series and their reciprocals -/

noncomputable section
open Complex Filter Nat
open scoped ArithmeticFunction.Moebius
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ} {s₀ s : ℂ}

/-- Although a Möbius twist need not be completely multiplicative, it still
respects coprime products. -/
theorem IsCompletelyMultiplicative.moebiusTwist_mul_of_coprime (hf : IsCompletelyMultiplicative f)
    {m n : ℕ} (hmn : m.Coprime n) :
    moebiusTwist f (m*n) = moebiusTwist f m * moebiusTwist f n := by
  simp only [moebiusTwist,hf.2.2,ArithmeticFunction.isMultiplicative_moebius.2 hmn,Int.cast_mul]
  ring

/-- The Möbius twist removes all local terms of degree at least two, even
outside the half-plane of convergence of the original series. -/
theorem IsCompletelyMultiplicative.localEulerSeries_moebiusTwist
    (hf : IsCompletelyMultiplicative f) (p : Nat.Primes) (s : ℂ) :
    localEulerSeries (moebiusTwist f) p s = localEulerFactor p (f p) s := by
  rw [localEulerSeries,tsum_eq_sum (s := {0,1})]
  · simp [localEulerFactor,moebiusTwist,hf.2.1,
      p.prop.ne_zero,ArithmeticFunction.moebius_apply_prime p.prop,cpow_neg,div_eq_mul_inv,
      sub_eq_add_neg]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [LSeries.term_def,moebiusTwist,ArithmeticFunction.moebius_apply_prime_pow p.prop hk.1,hk.2]

/-- In the domain of absolute convergence the original local series sums
to the reciprocal of the linear Euler factor. -/
theorem IsCompletelyMultiplicative.localEulerSeries_eq_inv (hf : IsCompletelyMultiplicative f)
    (hs : LSeriesSummable f s) (p : Nat.Primes) :
    localEulerSeries f p s = (localEulerFactor p (f p) s)⁻¹ := by
  simp only [localEulerSeries,hf.term_pow]
  rw [tsum_geometric_of_norm_lt_one (hf.norm_term_prime_lt_one hs p.prop),
    LSeries.term_of_ne_zero p.prop.ne_zero,div_eq_mul_inv,← cpow_neg,localEulerFactor]

/-- The product of reciprocal linear factors converges uniformly on each closed
right half-plane through a point of absolute convergence. -/
theorem IsCompletelyMultiplicative.hasProdUniformlyOn_eulerProduct
    (hf : IsCompletelyMultiplicative f) (hs : LSeriesSummable f s₀) :
    HasProdUniformlyOn (fun p : Nat.Primes => fun s : ℂ => (localEulerFactor p (f p) s)⁻¹)
      (LSeries f) {s : ℂ | s₀.re ≤ s.re} := by
  apply (hasProdUniformlyOn_localEulerSeries hf.2.1 (fun {m n} _ => hf.2.2 m n) hs).congr
  exact Eventually.of_forall fun P s ht => Finset.prod_congr rfl fun p _ =>
    hf.localEulerSeries_eq_inv (hs.of_re_le_re ht) p

/-- The product of the linear factors themselves represents the Möbius twist
on its own absolute half-plane, which can extend further to the left. -/
theorem IsCompletelyMultiplicative.hasProdUniformlyOn_moebiusTwist
    (hf : IsCompletelyMultiplicative f) (hs : LSeriesSummable (moebiusTwist f) s₀) :
    HasProdUniformlyOn (fun p : Nat.Primes => fun s : ℂ => localEulerFactor p (f p) s)
      (LSeries (moebiusTwist f)) {s : ℂ | s₀.re ≤ s.re} := by
  have h₁ : moebiusTwist f 1 = 1 := by simp [moebiusTwist,hf.2.1]
  apply (hasProdUniformlyOn_localEulerSeries h₁ hf.moebiusTwist_mul_of_coprime hs).congr
  exact Eventually.of_forall fun P s _ => Finset.prod_congr rfl fun p _ =>
    hf.localEulerSeries_moebiusTwist p s

/-- Uniform convergence to the reciprocal of the original series on the
closed half-plane to the right of an absolute convergence point of f. -/
theorem IsCompletelyMultiplicative.hasProdUniformlyOn_reciprocal
    (hf : IsCompletelyMultiplicative f) (hs : LSeriesSummable f s₀) :
    HasProdUniformlyOn (fun p : Nat.Primes => fun s : ℂ => localEulerFactor p (f p) s)
      (fun s => (LSeries f s)⁻¹) {s : ℂ | s₀.re ≤ s.re} :=
  (hf.hasProdUniformlyOn_moebiusTwist (LSeriesSummable_moebiusTwist hs)).congr_right
    fun _ ht => hf.LSeries_moebiusTwist (hs.of_re_le_re ht)

/-- In the twist's own absolute convergence region, all its zeros are explained
by the linear Euler factors. -/
theorem IsCompletelyMultiplicative.moebiusTwist_eq_zero_iff (hf : IsCompletelyMultiplicative f)
    (hs : LSeriesSummable (moebiusTwist f) s) :
    LSeries (moebiusTwist f) s = 0 ↔ ∃ p : Nat.Primes, (p:ℂ)^s = f p := by
  have h₁ : moebiusTwist f 1 = 1 := by simp [moebiusTwist,hf.2.1]
  rw [LSeries_eq_zero_iff_localEulerSeries h₁ hf.moebiusTwist_mul_of_coprime hs]
  exact exists_congr fun p => by
    rw [hf.localEulerSeries_moebiusTwist,localEulerFactor_eq_zero_iff p.prop.pos]

end AnalyticNumberTheory.DirichletSeries
