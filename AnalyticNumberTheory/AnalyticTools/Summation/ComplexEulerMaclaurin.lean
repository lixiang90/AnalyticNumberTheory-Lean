import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliKernels

/-! # Euler–Maclaurin summation of complex functions at arbitrary real endpoints -/

noncomputable section
open Complex Finset MeasureTheory Set
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Over a nonnegative real interval, summing over natural numbers
agrees with summing over integers. Both floors retain the convention
that the left endpoint is excluded and the right endpoint included. -/
theorem sum_Ioc_natFloor_eq_intFloor {E : Type*} [AddCommMonoid E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → E) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n = ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n := by
  rw [← Int.natCast_floor_eq_floor ha,← Int.natCast_floor_eq_floor hb]
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨Int.ofNat_lt.mpr hn.1,Int.ofNat_le.mpr hn.2⟩
  · exact fun _ _ _ _ h => Int.ofNat.inj h
  · intro z hz
    rw [Finset.mem_Ioc] at hz
    refine ⟨z.toNat,Finset.mem_Ioc.mpr (by omega),by omega⟩
  · intro n _
    simp

/-- First-order Euler–Maclaurin summation of a complex-valued function over a
half-open interval of arbitrary real endpoints, including the endpoint sawtooth terms. -/
theorem euler_maclaurin_first_order_Ioc_int_complex {a b : ℝ} (hab : a≤b) {f f' : ℝ→ℂ}
    (hf : ∀ t∈Icc a b,HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n =
      (∫ t in a..b,f t)+(∫ t in a..b,(sawtooth t:ℂ)*f' t)-
      ((sawtooth b:ℂ)*f b-(sawtooth a:ℂ)*f a) := by
  have hi : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (Icc a b) from fun t ht => (hf t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hab
  have hi' : IntervalIntegrable (fun t => (sawtooth t:ℂ)*f' t) volume a b := by
    simpa only [bernoulliKernel_one] using intervalIntegrable_bernoulliKernel_mul_complex 1 hab hf'
  have project (L : ℂ→L[ℝ]ℝ) :
      L (∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n) =
        L ((∫ t in a..b,f t)+(∫ t in a..b,(sawtooth t:ℂ)*f' t)-
          ((sawtooth b:ℂ)*f b-(sawtooth a:ℂ)*f a)) := by
    have hscale (v : ℝ) (z : ℂ) : L ((v:ℂ)*z)=v*L z := L.map_smul v z
    rw [map_sum,map_sub,map_add,map_sub,←L.intervalIntegral_comp_comm hi,←L.intervalIntegral_comp_comm hi']
    simp_rw [hscale]
    exact euler_maclaurin_first_order_Ioc_int hab
      (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hf t ht)) (L.continuous.comp_continuousOn hf')
  exact Complex.ext (project Complex.reCLM) (project Complex.imCLM)

/-- First-order Euler–Maclaurin summation of a complex-valued function over a
half-open interval of nonnegative real endpoints, including the endpoint sawtooth terms. -/
theorem euler_maclaurin_Ioc_real_complex {a b : ℝ} (ha : 0≤a) (hab : a≤b) {f f' : ℝ→ℂ}
    (hf : ∀ t∈Icc a b,HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n =
      (∫ t in a..b,f t)+(∫ t in a..b,(sawtooth t:ℂ)*f' t)-
      ((sawtooth b:ℂ)*f b-(sawtooth a:ℂ)*f a) := by
  rw [sum_Ioc_natFloor_eq_intFloor ha (ha.trans hab)]
  exact euler_maclaurin_first_order_Ioc_int_complex hab hf hf'

end AnalyticNumberTheory.AnalyticTools.Summation
