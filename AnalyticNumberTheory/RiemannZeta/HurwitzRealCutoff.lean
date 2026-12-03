import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliRemainder
import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurin

/-! # The Hurwitz Euler–Maclaurin formula at an arbitrary real cutoff -/

noncomputable section
open Set Complex Real Finset MeasureTheory HurwitzZeta
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The first Euler–Maclaurin correction at a real cutoff x. The partial sum includes
the last lattice point when x is an integer. -/
theorem hurwitzZeta_eq_eulerMaclaurin_real_cutoff {a x : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1)
    (hx : 0≤x) {s : ℂ} (hs : 0<s.re) (h₁ : s≠1) :
    hurwitzZeta a s=(∑ n ∈ Finset.Icc 0 ⌊x⌋₊,((n:ℂ)+(a:ℂ))^(-s))+
      ((x+a:ℝ):ℂ)^(1-s)/(s-1)+(sawtooth x:ℂ)*((x+a:ℝ):ℂ)^(-s)-
      s*∫ t in Set.Ioi x,hurwitzBernoulliIntegrand 1 a s t := by
  let f (t : ℝ) : ℂ := ((t+a:ℝ):ℂ)^(-s)
  let f' (t : ℝ) : ℂ := -s*((t+a:ℝ):ℂ)^(-(s+1))
  have hf (t : ℝ) (ht : t∈Set.Icc 0 x) : HasDerivAt f (f' t) t := by
    simpa only [f,f',show -s-1= -(s+1) by ring] using
      cpow_shift_hasDerivAt (t:=t) (a:=a) (add_pos_of_nonneg_of_pos ht.1 ha.1) (-s)
  have hf' : ContinuousOn f' (Set.Icc 0 x) := fun t ht =>
    (continuousAt_const.mul (cpow_shift_hasDerivAt (t:=t) (a:=a)
      (add_pos_of_nonneg_of_pos ht.1 ha.1) (-(s+1))).continuousAt).continuousWithinAt
  have hEM := euler_maclaurin_Ioc_real_complex le_rfl hx hf hf'
  have hprod : (fun t => (sawtooth t:ℂ)*f' t) = fun t => -s*hurwitzBernoulliIntegrand 1 a s t := by
    funext t;simp only [f',hurwitzBernoulliIntegrand,bernoulliKernel_one,Nat.cast_one];ring
  have hpow : (∫ t in (0:ℝ)..x,f t)=
      (((x+a:ℝ):ℂ)^(1-s)-(a:ℂ)^(1-s))/(1-s) := by
    have hn : (0:ℝ)∉uIcc a (x+a) := by
      rw [Set.uIcc_of_le (by linarith)];exact fun h => ha.1.not_ge h.1
    rw [show (∫ t in (0:ℝ)..x,f t)=∫ t in a..x+a,(t:ℂ)^(-s) by
      simpa only [f,zero_add] using intervalIntegral.integral_comp_add_right (fun t : ℝ => (t:ℂ)^(-s)) a
        (a:=0) (b:=x),integral_cpow (Or.inr ⟨(fun he : -s= -1 => h₁ (neg_injective he)),hn⟩),show -s+1=1-s by ring]
  rw [Nat.floor_zero,hprod,intervalIntegral.integral_const_mul,hpow] at hEM
  have hz : sawtooth 0= -1/2 := by norm_num [sawtooth]
  simp only [f,Complex.ofReal_add,Complex.ofReal_natCast,zero_add,Complex.ofReal_zero,hz,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] at hEM
  have hi (y : ℝ) (hy : 0≤y) := (hurwitzBernoulliTail_absolute 1 (add_pos_of_nonneg_of_pos hy ha.1)
    (s:=s) (by simpa using hs)).1
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hi 0 le_rfl) (hi x hx)
  have H := hurwitzZeta_eq_eulerMaclaurin_of_re_pos ha hs h₁
  have he : (fun u : ℝ => (sawtooth u:ℂ)*((u+a:ℝ):ℂ)^(-s-1))=hurwitzBernoulliIntegrand 1 a s := by
    funext t;simp only [hurwitzBernoulliIntegrand,bernoulliKernel_one,Nat.cast_one,neg_add_rev];congr 2;ring
  rw [he,←hsplit] at H
  rw [H,Finset.Icc_eq_cons_Ioc (Nat.zero_le ⌊x⌋₊),Finset.sum_cons,Nat.cast_zero,zero_add,hEM]
  push_cast
  rw [show 1-s= -(s-1) by ring,div_neg]
  ring

end AnalyticNumberTheory.RiemannZeta
