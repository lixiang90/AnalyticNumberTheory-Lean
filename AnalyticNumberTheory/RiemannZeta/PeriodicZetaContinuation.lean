import AnalyticNumberTheory.RiemannZeta.PeriodicZetaReflection

/-! # Continuing the reflected periodic zeta identity and removing its apparent pole -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

private theorem differentiableAt_periodicZetaReflectionFactor (a : UnitAddCircle) {s : ℂ} (hs : s≠1) :
    DifferentiableAt ℂ (periodicZetaReflectionFactor a) s := by
  have hb := mul_ne_zero (two_ne_zero : (2:ℂ)≠0) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2*(π:ℂ))^(-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hb)
  have hp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((π:ℂ)*I*z/2)) s := by fun_prop
  have hm : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(π:ℂ)*I*z/2)) s := by fun_prop
  exact hpow.mul ((hp.mul (differentiableAt_hurwitzZeta a hs)).add (hm.mul (differentiableAt_hurwitzZeta (-a) hs)))

private theorem differentiableAt_reflected_periodicZeta (a : UnitAddCircle) {s : ℂ}
    (hs : s≠0 ∨ a≠0) :
    DifferentiableAt ℂ (fun z : ℂ => expZeta a (1-z)/Complex.Gamma z) s := by
  have he : 1-s≠1 ∨ a≠0 := hs.imp_left (fun hn h => hn (by linear_combination -h))
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul
  · exact (differentiableAt_expZeta a (1-s) he).comp s
      (show DifferentiableAt ℂ (fun z : ℂ => 1-z) s by fun_prop)
  · exact Complex.differentiable_one_div_Gamma s

/-- The normalized inverse equation extends to the negative integers. At zero
it also holds whenever the shift is nonzero on the circle. -/
theorem expZeta_div_gamma_of_hurwitz (a : UnitAddCircle) {s : ℂ} (h₁ : s≠1) (h₀ : s≠0 ∨ a≠0) :
    expZeta a (1-s)/Complex.Gamma s=periodicZetaReflectionFactor a s := by
  let U := {z : ℂ | z≠1 ∧ (z≠0 ∨ a≠0)}
  have hrank : 1<Module.rank ℝ ℂ := by norm_num [Complex.rank_real_complex]
  have hdom : IsOpen U ∧ IsPreconnected U := by
    by_cases ha : a=0
    · have he : U=({1,0}ᶜ : Set ℂ) := by ext z;simp [U,ha,not_or]
      rw [he]
      have hfin : ({1,0}:Set ℂ).Finite := (finite_singleton 0).insert 1
      exact ⟨hfin.isClosed.isOpen_compl,(hfin.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected⟩
    · have he : U=({1}ᶜ : Set ℂ) := by ext z;simp [U,ha]
      rw [he]
      exact ⟨isOpen_compl_singleton,(isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected⟩
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => expZeta a (1-z)/Complex.Gamma z) U :=
    (show DifferentiableOn ℂ _ U from fun z hz =>
      (differentiableAt_reflected_periodicZeta a hz.2).differentiableWithinAt).analyticOnNhd hdom.1
  have hR : AnalyticOnNhd ℂ (periodicZetaReflectionFactor a) U :=
    (show DifferentiableOn ℂ _ U from fun z hz =>
      (differentiableAt_periodicZetaReflectionFactor a hz.1).differentiableWithinAt).analyticOnNhd hdom.1
  let w : ℂ := 1/2
  have hw : w∈U := ⟨by norm_num [w],Or.inl (by norm_num [w])⟩
  have ho : IsOpen {z : ℂ | 0<z.re ∧ z.re<1} :=
    (isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ))))
  have hn : (fun z : ℂ => expZeta a (1-z)/Complex.Gamma z) =ᶠ[𝓝 w] periodicZetaReflectionFactor a := by
    apply eventually_of_mem (ho.mem_nhds (show 0<w.re ∧ w.re<1 by norm_num [w]))
    intro z hz
    apply (div_eq_iff (Complex.Gamma_ne_zero_of_re_pos hz.1)).mpr
    rw [expZeta_one_sub_of_hurwitz_on_strip a hz.1 hz.2,mul_comm]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hdom.2 hw hn ⟨h₁,h₀⟩

/-- The functional equation for periodic zeta obtained by inverting the
Hurwitz pair and continuing the resulting normalized identity. -/
theorem expZeta_one_sub_of_hurwitz (a : UnitAddCircle) {s : ℂ}
    (hs : ∀ n : ℕ,s≠ -(n:ℂ)) (h₁ : s≠1) :
    expZeta a (1-s)=(2*(π:ℂ))^(-s)*Complex.Gamma s*
      (Complex.exp ((π:ℂ)*I*s/2)*hurwitzZeta a s+Complex.exp (-(π:ℂ)*I*s/2)*hurwitzZeta (-a) s) := by
  have H := (div_eq_iff (Complex.Gamma_ne_zero hs)).mp
    (expZeta_div_gamma_of_hurwitz a h₁ (Or.inl (by simpa using hs 0)))
  rw [H,periodicZetaReflectionFactor];ring

/-- At s=1 the two Hurwitz terms have poles with cancelling coefficients.
The punctured limit of the combination is the periodic zeta value at zero. -/
theorem tendsto_periodicZetaReflectionFactor_one (a : UnitAddCircle) :
    Tendsto (periodicZetaReflectionFactor a) (𝓝[≠] (1:ℂ)) (𝓝 (expZeta a 0)) := by
  have H := ((differentiableAt_reflected_periodicZeta a (s:=1) (Or.inl one_ne_zero)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=({1}ᶜ : Set ℂ)))
  simp only [sub_self,Complex.Gamma_one,div_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds (one_ne_zero : (1:ℂ)≠0))]
    with z hz h₀
  exact expZeta_div_gamma_of_hurwitz a hz (Or.inl h₀)

end AnalyticNumberTheory.RiemannZeta
