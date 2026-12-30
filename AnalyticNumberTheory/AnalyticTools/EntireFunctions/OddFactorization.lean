import AnalyticNumberTheory.AnalyticTools.EntireFunctions.MinimalHadamard
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Normalizing order-one factorizations by symmetry -/

noncomputable section
open Complex Filter
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- For an odd function with a simple zero at the origin, an even normalized
factor absorbs everything except the derivative at zero and the variable.
The remaining exponential of degree at most one must be constant. -/
theorem odd_linear_exponential_factor {f g : ℂ → ℂ} {a b d : ℂ}
    (ho : ∀ z, f (-z) = -f z) (hd : HasDerivAt f d 0)
    (hg : DifferentiableAt ℂ g 0) (he : ∀ z, g (-z) = g z) (h₀ : g 0 = 1)
    (h : ∀ z, f z = z * exp (a*z+b) * g z) :
    exp b = d ∧ a = 0 := by
  have hh (c : ℂ) : HasDerivAt (fun z => exp (c*z+b) * g z)
      (exp b * c + exp b * deriv g 0) 0 := by
    simpa [Pi.mul_def,h₀] using
      ((((hasDerivAt_id' (0:ℂ)).const_mul c).add_const b).cexp.mul hg.hasDerivAt)
  have hb : exp b = d := by
    have ht := (hasDerivAt_id' (0:ℂ)).mul (hh a)
    have ht' := ht.congr_of_eventuallyEq (f₁ := f)
      (Eventually.of_forall fun z => by rw [h z,Pi.mul_apply,mul_assoc])
    simpa [h₀] using ht'.unique hd
  have heq (z : ℂ) : exp (a*z+b) * g z = exp ((-a)*z+b) * g z := by
    by_cases hz : z = 0
    · simp [hz]
    apply mul_left_cancel₀ hz
    have hu := ho z
    rw [h (-z),h z,he z,mul_neg,neg_mul,neg_mul,neg_inj] at hu
    rw [neg_mul, ← mul_assoc, ← mul_assoc, hu]
  have hd' := (hh a).unique ((hh (-a)).congr_of_eventuallyEq (Eventually.of_forall heq))
  have ha := mul_left_cancel₀ (exp_ne_zero b) (add_right_cancel hd')
  exact ⟨hb,by linear_combination ha / 2⟩

/-- For an odd function of order at most one with a simple zero at zero,
an even canonical product leaves only the derivative as normalization. -/
theorem EnumeratesNonzeroZeros.odd_factorization {f : ℂ → ℂ} {a : ℕ → ℂ} {d : ℂ}
    (ha : EnumeratesNonzeroZeros f a) (hf : EntireOrderLe f 1)
    (ho : ∀ z, f (-z) = -f z) (hd : HasDerivAt f d 0) (hne : d ≠ 0)
    (he : ∀ z, canonicalProduct a (canonicalGenus a) (-z) =
      canonicalProduct a (canonicalGenus a) z) (z : ℂ) :
    f z = z * d * canonicalProduct a (canonicalGenus a) z := by
  have hf₀ : f 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linear_combination h / 2
  have hn : f ≠ 0 := by
    rintro rfl
    exact hne (hd.unique (hasDerivAt_const (0:ℂ) (0:ℂ)))
  have hm : analyticOrderNatAt f 0 = 1 := by
    rw [analyticOrderNatAt, (hf.1.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      hf₀ (by rwa [hd.deriv]), ENat.toNat_one]
  have hfin := hf.hasFiniteOrder zero_le_one
  obtain ⟨Q,hQ,h⟩ := ha.minimal_factorization hfin hn
  have hb : Q.natDegree ≤ 1 := hQ.trans (by
    simpa using Nat.floor_mono (exactOrder_le zero_le_one hf))
  obtain ⟨u,v,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hb
  simp only [hm,pow_one,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X] at h
  have hg := differentiable_canonicalProduct ha.ne_zero
    (summable_canonicalGenus ha.ne_zero (ha.finiteExponent hfin hn))
  obtain ⟨hv,hu⟩ := odd_linear_exponential_factor ho hd (hg 0) he
    (by simp [canonicalProduct]) h
  rw [h z,hu,zero_mul,zero_add,hv]

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
