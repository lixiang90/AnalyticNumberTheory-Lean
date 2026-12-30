import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CanonicalGenus

/-! # Changing the genus of a canonical product -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- The degree k coefficient contributed by increasing the primary factors from
genus k−1 to genus k, for a positive integer k with summable inverse powers. -/
def genusShiftCoeff (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  (∑' n, (a n)⁻¹ ^ k) / (k:ℂ)

/-- A single increment of genus adds just one term to the exponent of the factor. -/
theorem weierstrassPrimaryFactor_succ (p : ℕ) (z : ℂ) :
    weierstrassPrimaryFactor (p+1) z =
      weierstrassPrimaryFactor p z * exp (z^(p+1) / ((p+1:ℕ):ℂ)) := by
  rw [weierstrassPrimaryFactor, weierstrassPrimaryFactor,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ p+1), exp_add, mul_assoc]

variable {a : ℕ → ℂ} {p q : ℕ}

/-- The extra terms of the exponents form an absolutely convergent series
as soon as the lower genus is admissible. -/
theorem hasSum_genusShift {k : ℕ} (h : Summable (fun n => ‖a n‖ ^ (-(k:ℝ)))) (z : ℂ) :
    HasSum (fun n => (z / a n)^k / (k:ℂ)) (genusShiftCoeff a k * z^k) := by
  have hc : Summable (fun n => (a n)⁻¹ ^ k) := by
    apply Summable.of_norm
    exact h.congr (fun n => by rw [norm_pow,norm_inv,inv_pow,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast])
  unfold genusShiftCoeff
  convert (hc.hasSum.div_const (k:ℂ)).mul_right (z^k) using 1
  funext n
  rw [div_eq_mul_inv z,mul_pow]
  ring

/-- Raising the genus by one multiplies the canonical product by the exponential
of a single monomial. This identity holds also at the zeros of the products. -/
theorem canonicalProduct_succ (ha : ∀ n, a n ≠ 0)
    (h : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))) (z : ℂ) :
    canonicalProduct a (p+1) z =
      canonicalProduct a p z * exp (genusShiftCoeff a (p+1) * z^(p+1)) := by
  have hp := (multipliable_canonicalProduct ha h z).hasProd.mul (hasSum_genusShift h z).cexp
  exact (tprod_congr (fun n => weierstrassPrimaryFactor_succ p (z / a n))).trans hp.tprod_eq

/-- The finite correction polynomial for a change from genus p to genus q. -/
def genusShiftPolynomial (a : ℕ → ℂ) (p q : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc (p+1) q, Polynomial.monomial k (genusShiftCoeff a k)

/-- The correction has degree at most the target genus. -/
theorem natDegree_genusShiftPolynomial (a : ℕ → ℂ) (hpq : p ≤ q) :
    (genusShiftPolynomial a p q).natDegree ≤ q := by
  unfold genusShiftPolynomial
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ h)]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (ih.trans (Nat.le_succ _)) (Polynomial.natDegree_monomial_le _))

/-- The entire correction for a finite change of genus is explicit and never
vanishes. The equality is multiplicative and thus needs no deletion of zeros. -/
theorem canonicalProduct_change_genus (ha : ∀ n, a n ≠ 0)
    (h : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))) (hpq : p ≤ q) (z : ℂ) :
    canonicalProduct a q z =
      canonicalProduct a p z * exp ((genusShiftPolynomial a p q).eval z) := by
  unfold genusShiftPolynomial
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hs : Summable (fun n => ‖a n‖ ^ (-((q+1:ℕ):ℝ))) :=
      summable_norm_rpow_neg_of_le ha (by positivity) (by exact_mod_cast Nat.succ_le_succ hq) h
    rw [canonicalProduct_succ ha hs, ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ hq),
      Polynomial.eval_add, Polynomial.eval_monomial, exp_add, mul_assoc]

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
