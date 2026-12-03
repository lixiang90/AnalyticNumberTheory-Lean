import AnalyticNumberTheory.RiemannZeta.RationalZetaFourier
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaConvergence

/-! # The half shift and the ordinary alternating Dirichlet series -/

noncomputable section
open Set Finset Complex Real Filter HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.ExponentialSums
namespace AnalyticNumberTheory.RiemannZeta

private theorem circle_half : ZMod.toAddCircle (1:ZMod 2)=((1/2:ℝ):UnitAddCircle) := by
  rw [ZMod.toAddCircle_apply,show (1:ZMod 2).val=1 by decide]
  norm_num

private theorem sum_two (f : ZMod 2→ℂ) : ∑ j : ZMod 2,f j=f 0+f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2))={0,1} by rfl,Finset.sum_pair (by decide : (0:ZMod 2)≠1)]

/-- The half-shifted Hurwitz function is (2^s-1) times Riemann zeta away
from the pole, by the two-term residue-class decomposition. -/
theorem hurwitzZeta_half_eq_riemann {s : ℂ} (hs : s≠1) :
    hurwitzZeta ((1/2:ℝ):UnitAddCircle) s=((2:ℂ)^s-1)*riemannZeta s := by
  have h := expZeta_rational_fourier (0:ZMod 2) (Or.inr hs)
  simp only [map_zero,expZeta_zero,Nat.cast_ofNat,sum_two,zero_mul,
    AddChar.map_zero_eq_one,one_mul,hurwitzZeta_zero,circle_half,Complex.cpow_neg,←div_eq_inv_mul] at h
  have ht := (eq_div_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl (two_ne_zero : (2:ℂ)≠0)))).mp h
  linear_combination -ht

/-- The additive twist at one half alternates signs, beginning with -1.
Its analytic function is (2^(1-s)-1) times the Riemann zeta function. -/
theorem expZeta_half_eq_riemann {s : ℂ} (hs : s≠1) :
    expZeta ((1/2:ℝ):UnitAddCircle) s=((2:ℂ)^(1-s)-1)*riemannZeta s := by
  have h := expZeta_rational_fourier (1:ZMod 2) (Or.inr hs)
  have hc : ZMod.stdAddChar (1:ZMod 2)= -1 := by
    have h₁ := ZMod.stdAddChar_coe (N:=2) (1:ℤ)
    norm_num only [Int.cast_one,Nat.cast_ofNat,mul_one] at h₁
    rw [h₁,show 2*(π:ℂ)*I/2=π*I by ring,Complex.exp_pi_mul_I]
  simp only [Nat.cast_ofNat,sum_two,one_mul,map_zero,AddChar.map_zero_eq_one,
    hurwitzZeta_zero,circle_half,hc,neg_one_mul] at h
  rw [h,hurwitzZeta_half_eq_riemann hs,Complex.cpow_sub 1 s two_ne_zero,Complex.cpow_one,Complex.cpow_neg]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (two_ne_zero : (2:ℂ)≠0))]
  ring

/-- The alternating series in natural order converges throughout Re s > 0,
with positive first coefficient; its value is minus the half-periodic zeta. -/
theorem tendsto_alternatingDirichlet {s : ℂ} (hs : 0<s.re) :
    Tendsto (fun N : ℕ => ∑ n∈Finset.range N,(-1:ℂ)^n/((n:ℂ)+1)^s)
      atTop (𝓝 (-expZeta ((1/2:ℝ):UnitAddCircle) s)) := by
  have hn : ((1/2:ℝ):UnitAddCircle)≠0 := fun h =>
    (show (1/2:ℝ)≠0 by norm_num) ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1/2:ℝ)∈Set.Ico 0 1)).mp h)
  have H := ((tendstoLocallyUniformlyOn_periodicZeta hn).tendsto_at (a:=s) hs).neg
  apply H.congr
  intro N
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hp : Complex.exp (2*π*I*((1/2:ℝ):ℂ)*((n:ℂ)+1))=(-1:ℂ)^(n+1) := by
    rw [show 2*(π:ℂ)*I*((1/2:ℝ):ℂ)*((n:ℂ)+1)=((n+1:ℕ):ℂ)*(π*I) by push_cast;ring,
      Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  rw [hurwitzTwistedTerm,hp,pow_succ];ring

end AnalyticNumberTheory.RiemannZeta
