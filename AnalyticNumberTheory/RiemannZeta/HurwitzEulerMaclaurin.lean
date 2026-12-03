import AnalyticNumberTheory.RiemannZeta.HurwitzRealCutoff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # All-order Euler–Maclaurin continuation for Hurwitz zeta at real cutoffs -/

noncomputable section
open Set Complex Real Finset HurwitzZeta MeasureTheory Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The jth endpoint correction is the rising factorial (s)_j times b_{j+1}(x)
and the power (x+a)^(-s-j). -/
def hurwitzEulerMaclaurinTerm (j : ℕ) (a x : ℝ) (s : ℂ) : ℂ :=
  (ascPochhammer ℂ j).eval s*(bernoulliKernel (j+1) x:ℂ)*((x+a:ℝ):ℂ)^(-(s+j))

/-- Finite Dirichlet sum, integral term, endpoint corrections and the order-k
improper Bernoulli remainder, for the inclusive cutoff 0 ≤ n ≤ x. -/
def hurwitzEulerMaclaurinExpansion (k : ℕ) (a x : ℝ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 0 ⌊x⌋₊,((n:ℂ)+(a:ℂ))^(-s))+((x+a:ℝ):ℂ)^(1-s)/(s-1)+
    (∑ j ∈ range k,hurwitzEulerMaclaurinTerm j a x s)-
    (ascPochhammer ℂ k).eval s*hurwitzBernoulliRemainder k a x s

/-- Adjacent Euler–Maclaurin expressions agree whenever Re s + k is positive. -/
theorem hurwitzEulerMaclaurinExpansion_succ (k : ℕ) {a x : ℝ} (hx : 0<x+a) {s : ℂ} (hs : 0<s.re+k) :
    hurwitzEulerMaclaurinExpansion (k+1) a x s=hurwitzEulerMaclaurinExpansion k a x s := by
  rw [hurwitzEulerMaclaurinExpansion,hurwitzEulerMaclaurinExpansion,sum_range_succ,
    hurwitzBernoulliRemainder_eq_integral (k:=k+1) (by omega) hx (by push_cast;linarith),
    hurwitzBernoulliRemainder,hurwitzEulerMaclaurinTerm,ascPochhammer_succ_eval]
  ring

private theorem expansion_right {a x : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) (hx : 0≤x)
    {s : ℂ} (hs : 0<s.re) (h₁ : s≠1) (k : ℕ) :
    hurwitzZeta a s=hurwitzEulerMaclaurinExpansion (k+1) a x s := by
  have hp := add_pos_of_nonneg_of_pos hx ha.1
  induction k with
  | zero =>
    rw [hurwitzEulerMaclaurinExpansion,sum_range_one,hurwitzEulerMaclaurinTerm,
      hurwitzBernoulliRemainder_eq_integral (k:=1) le_rfl hp (by simpa using hs)]
    simpa only [ascPochhammer_zero,Polynomial.eval_one,ascPochhammer_succ_eval,Nat.cast_zero,
      add_zero,zero_add,one_mul,bernoulliKernel_one] using hurwitzZeta_eq_eulerMaclaurin_real_cutoff ha hx hs h₁
  | succ k ih =>
    rw [hurwitzEulerMaclaurinExpansion_succ (k+1) hp (by positivity)]
    exact ih

private theorem differentiableAt_expansion (k : ℕ) {a x : ℝ} (ha : 0<a) (hx : 0≤x)
    {s : ℂ} (hs : 0<s.re+k) (h₁ : s≠1) :
    DifferentiableAt ℂ (hurwitzEulerMaclaurinExpansion k a x) s := by
  have hp := add_pos_of_nonneg_of_pos hx ha
  have hb := Complex.ofReal_ne_zero.mpr hp.ne'
  have ht (j : ℕ) : DifferentiableAt ℂ (hurwitzEulerMaclaurinTerm j a x) s := by
    exact ((ascPochhammer ℂ j).differentiableAt.mul_const _).mul
      ((differentiableAt_id.add_const (j:ℂ)).neg.const_cpow (Or.inl hb))
  have hsum : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Icc 0 ⌊x⌋₊,((n:ℂ)+(a:ℂ))^(-z)) s := by
    apply DifferentiableAt.fun_sum
    intro n _
    have hn : (n:ℂ)+(a:ℂ)≠0 := by exact_mod_cast (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha).ne'
    exact differentiableAt_id.neg.const_cpow (Or.inl hn)
  have hmain : DifferentiableAt ℂ (fun z : ℂ => ((x+a:ℝ):ℂ)^(1-z)/(z-1)) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl hb) |>.div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr h₁)
  exact ((hsum.add hmain).add (DifferentiableAt.fun_sum fun j _ => ht j)).sub
    ((ascPochhammer ℂ k).differentiableAt.mul (differentiableAt_hurwitzBernoulliRemainder k hp hs))

/-- At every real cutoff x ≥ 0 and positive order k the Euler–Maclaurin expansion gives Hurwitz
zeta on Re s > -k away from s=1. Its remainder is a genuine limit of finite interval integrals. -/
theorem hurwitzZeta_eulerMaclaurin_all_orders {a x : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) (hx : 0≤x)
    {k : ℕ} (hk : 1≤k) {s : ℂ} (hs : -(k:ℝ)<s.re) (h₁ : s≠1) :
    hurwitzZeta a s=hurwitzEulerMaclaurinExpansion k a x s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  by_cases hpos : 0<s.re
  · exact expansion_right ha hx hpos h₁ m
  let U := {z : ℂ | -((m+1:ℕ):ℝ)<z.re ∧ z.re<1}
  have ho : IsOpen U := (isOpen_lt (continuous_const (y:= -((m+1:ℕ):ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ))))
  have hconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (-((m+1:ℕ):ℝ))).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hne {z : ℂ} (hz : z.re<1) : z≠1 := by intro e;subst z;norm_num at hz
  have hL : AnalyticOnNhd ℂ (hurwitzZeta a) U :=
    (show DifferentiableOn ℂ (hurwitzZeta a) U from fun _ hz =>
      (differentiableAt_hurwitzZeta _ (hne hz.2)).differentiableWithinAt).analyticOnNhd ho
  have hR : AnalyticOnNhd ℂ (hurwitzEulerMaclaurinExpansion (m+1) a x) U :=
    (show DifferentiableOn ℂ _ U from fun z hz => (differentiableAt_expansion (m+1) ha.1 hx
      (by linarith only [hz.1] : 0<z.re+((m+1:ℕ):ℝ)) (hne hz.2)).differentiableWithinAt).analyticOnNhd ho
  let w : ℂ := 1/2
  have hw : w∈U := by
    change -((m+1:ℕ):ℝ)<w.re ∧ w.re<1
    have e : w.re=1/2 := by norm_num [w]
    rw [e];push_cast;constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hnear : hurwitzZeta a =ᶠ[𝓝 w] hurwitzEulerMaclaurinExpansion (m+1) a x := by
    have op : IsOpen {z : ℂ | 0<z.re ∧ z.re<1} :=
      (isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ))))
    exact eventually_of_mem (op.mem_nhds (show 0<w.re ∧ w.re<1 by norm_num [w]))
      fun z hz => expansion_right ha hx hz.1 (hne hz.2) m
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hconn hw hnear ⟨hs,by linarith⟩

end AnalyticNumberTheory.RiemannZeta
