import AnalyticNumberTheory.RiemannZeta.HurwitzHankel
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalSpecialDerivatives
import Mathlib.Analysis.Normed.Module.Connected

/-! # Hankel continuation for Hurwitz zeta and the contour value at its pole -/

noncomputable section
open Complex Real Filter Set HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

private theorem hankel_jump (s : ℂ) :
    Complex.exp (s*(2*π*I))-1 = 2*I*Complex.exp ((π:ℂ)*s*I)*Complex.sin ((π:ℂ)*s) := by
  let z := (π:ℂ)*s*I
  have he := Complex.exp_ne_zero z
  rw [show s*(2*π*I)=z+z by dsimp only [z];ring,Complex.exp_add,Complex.sin,
    show -((π:ℂ)*s)*I = -z by dsimp only [z];ring,Complex.exp_neg]
  change Complex.exp z*Complex.exp z-1 = 2*I*Complex.exp z*((((Complex.exp z)⁻¹-Complex.exp z)*I)/2)
  calc
    _ = -I^2*(Complex.exp z*Complex.exp z-1) := by rw [I_sq];ring
    _ = _ := by field_simp [he];ring

private theorem hankel_on_open {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X)
    {s : ℂ} (hs : 1<s.re) (ht : 0<s.im) :
    hurwitzHankel a X s = 2*π*I*Complex.exp ((π:ℂ)*s*I)*hurwitzZeta a s/Complex.Gamma (1-s) := by
  have hπ : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin ((π:ℂ)*s)≠0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
    have eq := congrArg Complex.im hk
    simp [Complex.mul_im] at eq
    exact ht.ne' eq
  have hprod := (eq_div_iff hsin).mp (Complex.Gamma_mul_Gamma_one_sub s)
  have hg : Complex.Gamma (1-s)≠0 := by intro h;rw [h,mul_zero,zero_mul] at hprod;exact hπ hprod.symm
  apply (eq_div_iff hg).mpr
  rw [hurwitzHankel_eq_on_right ha hX hs,hankel_jump]
  calc
    _ = (2*I*Complex.exp ((π:ℂ)*s*I)*hurwitzZeta a s)*
        (Complex.Gamma s*Complex.Gamma (1-s)*Complex.sin ((π:ℂ)*s)) := by ring
    _ = _ := by rw [hprod];ring

/-- The Hankel contour equals the reflected reciprocal-Gamma multiple
of Hurwitz zeta at every complex s other than one. In particular it
represents negative integral weights without evaluating Γ(s) at a pole. -/
theorem hurwitzHankel_eq_reflected {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X)
    {s : ℂ} (hs : s≠1) :
    hurwitzHankel a X s = 2*π*I*Complex.exp ((π:ℂ)*s*I)*hurwitzZeta a s/Complex.Gamma (1-s) := by
  let R := fun z : ℂ => 2*π*I*Complex.exp ((π:ℂ)*z*I)*hurwitzZeta a z/Complex.Gamma (1-z)
  let S := ({1}ᶜ : Set ℂ)
  have hleft : AnalyticOnNhd ℂ (hurwitzHankel a X) S :=
    (differentiable_hurwitzHankel ha.1 hX).differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hright : AnalyticOnNhd ℂ R S := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    dsimp only [R,div_eq_mul_inv]
    apply DifferentiableAt.mul
    · exact (show DifferentiableAt ℂ (fun w : ℂ => 2*π*I*Complex.exp ((π:ℂ)*w*I)) z by fun_prop).mul
        (differentiableAt_hurwitzZeta _ hz)
    · exact (Complex.differentiable_one_div_Gamma.comp (show Differentiable ℂ (fun w : ℂ => 1-w) by fun_prop)) z
  let w : ℂ := 2+I
  have hw : w∈S := by change w≠1;intro h;have e:=congrArg Complex.im h;norm_num [w] at e
  have hop : IsOpen {z : ℂ | 1<z.re ∧ 0<z.im} :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).inter (isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_im)
  have hev : hurwitzHankel a X =ᶠ[𝓝 w] R :=
    eventually_of_mem (hop.mem_nhds (show 1<w.re ∧ 0<w.im by norm_num [w])) (fun z hz => hankel_on_open ha hX hz.1 hz.2)
  have hconn : IsPreconnected S :=
    (isConnected_compl_singleton_of_one_lt_rank (by norm_num [Complex.rank_real_complex] : 1<Module.rank ℝ ℂ) 1).isPreconnected
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright hconn hw hev hs

/-- At the pole s=1 of Hurwitz zeta the entire Hankel contour has value
2πi, independently of the shift and the circle radius. -/
theorem hurwitzHankel_one {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X) :
    hurwitzHankel a X 1=2*π*I := by
  have hg₀ : HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹) 1 0 := by
    simpa using AnalyticNumberTheory.AnalyticTools.Gamma.hasDerivAt_invGamma_neg_nat 0
  have hg : HasDerivAt (fun s : ℂ => (Complex.Gamma (1-s))⁻¹) (-1) 1 := by
    have hd := (hasDerivAt_id (1:ℂ)).const_sub (1:ℂ)
    simpa [Function.comp_def] using (show HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹) 1 (1-1) by simpa using hg₀).comp 1 hd
  have hcancel : Tendsto (fun s : ℂ => hurwitzZeta a s*(Complex.Gamma (1-s))⁻¹) (𝓝[≠] 1) (𝓝 (-1)) := by
    have h := hg.tendsto_slope.mul (hurwitzZeta_residue_one (a:UnitAddCircle))
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z (hz : z≠1)
    simp only [slope_def_field,sub_self,Complex.Gamma_zero,inv_zero,sub_zero]
    field_simp [sub_ne_zero.mpr hz]
  have he : Continuous (fun z : ℂ => 2*π*I*Complex.exp ((π:ℂ)*z*I)) := by fun_prop
  have hh := ((he.tendsto 1).mono_left nhdsWithin_le_nhds).mul hcancel
  simp only [mul_one,Complex.exp_pi_mul_I,mul_neg_one,neg_neg] at hh
  have hi : Tendsto (hurwitzHankel a X) (𝓝[≠] 1) (𝓝 (hurwitzHankel a X 1)) :=
    (differentiable_hurwitzHankel ha.1 hX 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique hi
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : z≠1)
  rw [hurwitzHankel_eq_reflected ha hX hz,div_eq_mul_inv]
  ring

/-- Any two admissible radii give the same contour at every weight. -/
theorem hurwitzHankel_radius_independent {a X Y : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) (hY : HurwitzHankelRadius a Y) :
    hurwitzHankel a X=hurwitzHankel a Y := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hurwitzHankel_one ha hX,hurwitzHankel_one ha hY]
  · rw [hurwitzHankel_eq_reflected ha hX hs,hurwitzHankel_eq_reflected ha hY hs]

end AnalyticNumberTheory.RiemannZeta
