import AnalyticNumberTheory.DirichletSeries.Convergence
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.Field.GeomSum

/-! # Ordered and absolute convergence of unit-circle geometric twists -/

noncomputable section
open Finset Real Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

private theorem geometric_increment {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1) {M N : ℕ} (hMN : M≤N) :
    ‖dirichletPartialSum (fun n => q^n) 0 N-dirichletPartialSum (fun n => q^n) 0 M‖≤2/‖q-1‖ := by
  rw [dirichletPartialSum_sub_eq_sum_Ioc _ _ hMN]
  have he : ∑ n ∈ Ioc M N,LSeries.term (fun j => q^j) 0 n=∑ n∈Ico (M+1) (N+1),q^n := by
    have hset : Ioc M N=Ico (M+1) (N+1) := by ext k;simp
    rw [←hset];apply sum_congr rfl;intro n hn
    simp [LSeries.term_of_ne_zero (show n≠0 by have := (mem_Ioc.mp hn).1;omega)]
  rw [he,geom_sum_Ico h₁ (by omega : M+1≤N+1),norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa [norm_pow,hq,one_add_one_eq_two] using norm_sub_le (q^(N+1)) (q^(M+1))

/-- Abel summation and the finite geometric identity give an explicit
truncation estimate uniform in the upper limit. -/
theorem norm_unitTwist_partialSum_sub_le {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1)
    {s : ℂ} (hs : 0<s.re) {M N : ℕ} (hMN : M≤N) :
    ‖dirichletPartialSum (fun n => q^n) s N-dirichletPartialSum (fun n => q^n) s M‖≤
      (2/‖q-1‖)*(‖s‖/s.re)*((M+1:ℕ):ℝ)^(-s.re) := by
  simpa using norm_dirichletPartialSum_sub_le (fun n => q^n) (s₀:=0) (s:=s) hs hMN
    (fun k hk => geometric_increment hq h₁ (mem_Icc.mp hk).1)

private theorem converges_unitTwist {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1) {s : ℂ} (hs : 0<s.re) :
    DirichletConvergesAt (fun n => q^n) s := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have ht := ((tendsto_rpow_neg_atTop hs).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul ((2/‖q-1‖)*(‖s‖/s.re))
  rw [mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨M,fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (norm_unitTwist_partialSum_sub_le hq h₁ hs hn).trans_lt (hM M le_rfl)

/-- For a nontrivial unit twist, the natural-order Dirichlet series converges
exactly on the open right half-plane, including conditional convergence
on 0 < Re s ≤ 1. -/
theorem dirichletConvergesAt_unitTwist_iff {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1) (s : ℂ) :
    DirichletConvergesAt (fun n => q^n) s ↔ 0<s.re := by
  refine ⟨?_,converges_unitTwist hq h₁⟩
  intro hc
  by_contra! hs
  have ht := ((hc.tendsto.comp (tendsto_add_atTop_nat 1)).sub hc.tendsto).norm
  have hz : Tendsto (fun n : ℕ => ‖LSeries.term (fun j => q^j) s (n+1)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,dirichletPartialSum_succ] using ht
  have hlow (n : ℕ) : 1≤‖LSeries.term (fun j => q^j) s (n+1)‖ := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),norm_div,norm_pow,hq,one_pow,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),one_div,←Real.rpow_neg (by positivity)]
    exact Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (neg_nonneg.mpr hs)
  exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) (ge_of_tendsto hz (.of_forall hlow))

/-- The ordinary convergence abscissa of a nontrivial unit twist is zero. -/
theorem abscissaOfConvergence_unitTwist {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1) :
    abscissaOfConvergence (fun n => q^n)=0 := by
  apply le_antisymm
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro t ht
    exact abscissaOfConvergence_le_of_dirichletConvergesAt
      (converges_unitTwist (s:=(t:ℂ)) hq h₁ (EReal.coe_pos.mp ht))
  · apply le_of_not_gt;intro h
    have hc := dirichletConvergesAt_of_abscissaOfConvergence_lt_re (s:=0) (by simpa using h)
    exact (lt_irrefl (0:ℝ)) ((dirichletConvergesAt_unitTwist_iff hq h₁ 0).mp hc)

/-- The absolute convergence half-plane is Re s > 1 for every unit twist. -/
theorem LSeriesSummable_unitTwist_iff {q : ℂ} (hq : ‖q‖=1) (s : ℂ) :
    LSeriesSummable (fun n => q^n) s ↔ 1<s.re := by
  rw [←LSeriesSummable_one_iff,LSeriesSummable,LSeriesSummable,
    ←summable_norm_iff (f:=LSeries.term (fun n => q^n) s),←summable_norm_iff (f:=LSeries.term 1 s)]
  apply summable_congr
  intro n
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simp [LSeries.term_of_ne_zero hn,hq]

/-- Error bound for the ordinary sum after the first M positive integers. -/
theorem norm_unitTwist_sum_sub_partialSum_le {q : ℂ} (hq : ‖q‖=1) (h₁ : q≠1)
    {s : ℂ} (hs : 0<s.re) (M : ℕ) :
    ‖dirichletSum (fun n => q^n) s-dirichletPartialSum (fun n => q^n) s M‖≤
      (2/‖q-1‖)*(‖s‖/s.re)*((M+1:ℕ):ℝ)^(-s.re) := by
  apply le_of_tendsto (((converges_unitTwist hq h₁ hs).tendsto.sub_const _).norm)
  filter_upwards [eventually_ge_atTop M] with N hN using norm_unitTwist_partialSum_sub_le hq h₁ hs hN

end AnalyticNumberTheory.DirichletSeries
