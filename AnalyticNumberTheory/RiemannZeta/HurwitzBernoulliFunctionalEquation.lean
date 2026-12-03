import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliFourierLimit
import AnalyticNumberTheory.RiemannZeta.HurwitzDualFourierSeries
import Mathlib.Analysis.Normed.Module.Connected

/-! # The Hurwitz functional equation from Euler–Maclaurin summation -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

private theorem dualMode_two_step {s : ℂ} (hs : s≠0) (hs' : s≠ -1) {ω : ℝ} (hω : ω≠0) :
    -(s*(s+1))*(1/(ω:ℂ)^2)*hurwitzDualMode (s+2) ω=hurwitzDualMode s ω := by
  have hn : -s-1≠0 := by intro e;apply hs';linear_combination -e
  have hΓ : Complex.Gamma (1-s)=s*(s+1)*Complex.Gamma (-s-1) := by
    have h := Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs)
    have h' := Complex.Gamma_add_one (-s-1) hn
    rw [show -s+1=1-s by ring] at h
    rw [show -s-1+1= -s by ring] at h'
    rw [h,h'];ring
  have hf : hurwitzFrequency ω^2= -(ω:ℂ)^2 := by simp only [hurwitzFrequency,mul_pow,neg_sq,Complex.I_sq];ring
  rw [hurwitzDualMode,hurwitzDualMode,show s+2-1=s-1+2 by ring,
    Complex.cpow_add _ _ (hurwitzFrequency_ne hω),Complex.cpow_two,hf,hΓ,show 1-(s+2)= -s-1 by ring]
  field_simp [Complex.ofReal_ne_zero.mpr hω]

private theorem pair_two_step {s : ℂ} (hs : s≠0) (hs' : s≠ -1) (a : ℝ) (n : ℕ) :
    -(s*(s+1))*((bernoulliFourierWeight n:ℂ)*hurwitzPair a n (hurwitzDualMode (s+2)))=
      hurwitzPair a n (hurwitzDualMode s) := by
  have hw := (hurwitzOmega_pos n).ne'
  have h := dualMode_two_step hs hs' hw
  have h' := dualMode_two_step hs hs' (neg_ne_zero.mpr hw)
  have hc : (bernoulliFourierWeight n:ℂ)=1/(hurwitzOmega n:ℂ)^2 := by
    unfold bernoulliFourierWeight hurwitzOmega
    push_cast
    congr 1
    ring
  simp only [Complex.ofReal_neg,neg_sq] at h'
  rw [hurwitzPair,hurwitzPair,hc]
  linear_combination hurwitzShift a (hurwitzOmega n)*h + hurwitzShift a (-hurwitzOmega n)*h'

/-- Evaluation of the second Bernoulli integral by its Fourier modes proves the
functional equation first on 2 < Re v < 3, where both periodic Dirichlet series
are absolutely convergent. -/
theorem hurwitzZeta_one_sub_fourier_on_strip {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {v : ℂ}
    (hl : 2<v.re) (hr : v.re<3) :
    hurwitzZeta a (1-v)=Complex.Gamma v*hurwitzFourierFactor a v := by
  let s := 1-v
  have hsl : -2<s.re := by dsimp [s];linarith
  have hsr : s.re< -1 := by dsimp [s];linarith
  have hs : s≠0 := by intro e;rw [e] at hsr;norm_num at hsr
  have hs' : s≠ -1 := by intro e;rw [e] at hsr;norm_num at hsr
  change hurwitzZeta a s=_
  rw [hurwitzZeta_eq_bernoulliFourierMellin ha hsl hsr,←tsum_mul_left]
  calc
    _ = ∑' n,hurwitzPair a n (hurwitzDualMode s) := tsum_congr (pair_two_step hs hs' a)
    _ = _ := (hasSum_hurwitzPair_dualMode a (by linarith : 1<v.re)).tsum_eq

/-- Analytic continuation of the Bernoulli proof after removing the gamma
factor. This identity includes the negative integers. -/
theorem hurwitzZeta_div_gamma_of_bernoulli {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {v : ℂ}
    (h₀ : v≠0) (h₁ : v≠1 ∨ (a:UnitAddCircle)≠0) :
    hurwitzZeta a (1-v)/Complex.Gamma v=hurwitzFourierFactor a v := by
  let U := {z : ℂ | z≠0 ∧ (z≠1 ∨ (a:UnitAddCircle)≠0)}
  have hrank : 1<Module.rank ℝ ℂ := by norm_num [Complex.rank_real_complex]
  have hdom : IsOpen U ∧ IsPreconnected U := by
    by_cases haz : (a:UnitAddCircle)=0
    · have he : U=({0,1}ᶜ : Set ℂ) := by ext z;simp [U,haz,not_or]
      rw [he]
      have hfin : ({0,1}:Set ℂ).Finite := (finite_singleton 1).insert 0
      exact ⟨hfin.isClosed.isOpen_compl,(hfin.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected⟩
    · have he : U=({0}ᶜ : Set ℂ) := by ext z;simp [U,haz]
      rw [he]
      exact ⟨isOpen_compl_singleton,(isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected⟩
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta a (1-z)/Complex.Gamma z) U := by
    apply DifferentiableOn.analyticOnNhd _ hdom.1
    intro z hz
    have hn : 1-z≠1 := by intro e;apply hz.1;linear_combination -e
    have hd := (differentiableAt_hurwitzZeta (a:UnitAddCircle) hn).comp z
      (show DifferentiableAt ℂ (fun u : ℂ => 1-u) z by fun_prop)
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun u : ℂ => hurwitzZeta a (1-u)/Complex.Gamma u) z
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · exact hd
    · exact Complex.differentiable_one_div_Gamma z
  have hR : AnalyticOnNhd ℂ (hurwitzFourierFactor a) U :=
    (show DifferentiableOn ℂ (hurwitzFourierFactor a) U from fun z hz =>
      (differentiableAt_hurwitzFourierFactor a hz.2).differentiableWithinAt).analyticOnNhd hdom.1
  let w : ℂ := 5/2
  have hw : w∈U := ⟨by norm_num [w],Or.inl (by norm_num [w])⟩
  have ho : IsOpen {z : ℂ | 2<z.re ∧ z.re<3} :=
    (isOpen_lt (continuous_const (y:=(2:ℝ))) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (continuous_const (y:=(3:ℝ))))
  have near : (fun z : ℂ => hurwitzZeta a (1-z)/Complex.Gamma z) =ᶠ[𝓝 w] hurwitzFourierFactor a := by
    apply eventually_of_mem (ho.mem_nhds (show 2<w.re ∧ w.re<3 by norm_num [w]))
    intro z hz
    apply (div_eq_iff (Complex.Gamma_ne_zero_of_re_pos (lt_trans (by norm_num) hz.1))).mpr
    rw [hurwitzZeta_one_sub_fourier_on_strip ha hz.1 hz.2,mul_comm]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hdom.2 hw near ⟨h₀,h₁⟩

/-- Hurwitz's functional equation proved by Euler–Maclaurin summation and the
Fourier series of b₂; the shift a=1 gives the Riemann case. -/
theorem hurwitzZeta_one_sub_of_bernoulli {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {v : ℂ}
    (hv : ∀ n : ℕ,v≠ -(n:ℂ)) (h₁ : v≠1 ∨ (a:UnitAddCircle)≠0) :
    hurwitzZeta a (1-v)=(2*(π:ℂ))^(-v)*Complex.Gamma v*
      (Complex.exp (-(π:ℂ)*I*v/2)*expZeta a v+Complex.exp ((π:ℂ)*I*v/2)*expZeta (-(a:UnitAddCircle)) v) := by
  have H := (div_eq_iff (Complex.Gamma_ne_zero hv)).mp
    (hurwitzZeta_div_gamma_of_bernoulli ha (by simpa using hv 0) h₁)
  rw [H,hurwitzFourierFactor];ring

/-- At the endpoint a=1 the two periodic Dirichlet series agree and the
Fourier phases give the cosine in Riemann's functional equation. -/
theorem riemannZeta_one_sub_of_bernoulli {v : ℂ} (hv : ∀ n : ℕ,v≠ -(n:ℂ)) (h₁ : v≠1) :
    riemannZeta (1-v)=2*(2*(π:ℂ))^(-v)*Complex.Gamma v*Complex.cos ((π:ℂ)*v/2)*riemannZeta v := by
  have H := hurwitzZeta_one_sub_of_bernoulli (a:=1) ⟨zero_lt_one,le_rfl⟩ hv (Or.inl h₁)
  rw [AddCircle.coe_period,neg_zero,hurwitzZeta_zero,expZeta_zero] at H
  rw [H,Complex.cos,show ((π:ℂ)*v/2)*I=π*I*v/2 by ring,show -((π:ℂ)*v/2)*I= -(π:ℂ)*I*v/2 by ring]
  ring

end AnalyticNumberTheory.RiemannZeta
