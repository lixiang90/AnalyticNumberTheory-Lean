import AnalyticNumberTheory.RiemannZeta.HalfShiftZeta

/-! # Explicit infinite families of zeros on the dyadic vertical lines -/

noncomputable section
open Set Real Complex Filter Finset HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The k-th imaginary period of the function s ↦ 2^s. -/
def dyadicImaginaryPeriod (k : ℤ) : ℂ := (((k:ℝ)*(2*π)/Real.log 2:ℝ):ℂ)*I

private theorem log_two_pos : 0<Real.log 2 := Real.log_pos (by norm_num)

/-- The dyadic imaginary periods have real part zero and exponentiate to one. -/
theorem dyadicImaginaryPeriod_properties (k : ℤ) :
    (dyadicImaginaryPeriod k).re=0 ∧ (2:ℂ)^(dyadicImaginaryPeriod k)=1 := by
  refine ⟨by simp only [dyadicImaginaryPeriod,Complex.mul_I_re,Complex.ofReal_im,neg_zero],?_⟩
  rw [Complex.cpow_def_of_ne_zero two_ne_zero]
  have hlog : Complex.log 2=(Real.log 2:ℂ) := by norm_cast
  rw [hlog,dyadicImaginaryPeriod]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr log_two_pos.ne']
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr log_two_pos.ne')

/-- Distinct integer indices give distinct ordinates of the dyadic lattice. -/
theorem injective_dyadicImaginaryPeriod : Function.Injective dyadicImaginaryPeriod := by
  intro k l h
  have he := congrArg Complex.im h
  simp only [dyadicImaginaryPeriod,Complex.mul_I_im,Complex.ofReal_re] at he
  have hr := (div_left_inj₀ log_two_pos.ne').mp he
  exact_mod_cast (mul_left_inj' (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hr

/-- On the imaginary axis every dyadic period is a zero of the half-shifted
Hurwitz zeta function, including the origin. -/
theorem hurwitzZeta_half_dyadic_zero (k : ℤ) :
    hurwitzZeta ((1/2:ℝ):UnitAddCircle) (dyadicImaginaryPeriod k)=0 := by
  obtain ⟨hr,hp⟩ := dyadicImaginaryPeriod_properties k
  have hn : dyadicImaginaryPeriod k≠1 := fun e => by rw [e] at hr;norm_num at hr
  rw [hurwitzZeta_half_eq_riemann hn,hp,sub_self,zero_mul]

/-- At each nonzero dyadic ordinate on Re s = 1, the ordinary alternating
Dirichlet partial sums converge to zero. -/
theorem alternatingDirichlet_dyadic_zero {k : ℤ} (hk : k≠0) :
    Tendsto (fun N : ℕ => ∑ n∈Finset.range N,(-1:ℂ)^n/((n:ℂ)+1)^(1+dyadicImaginaryPeriod k))
      atTop (𝓝 0) := by
  obtain ⟨hr,hp⟩ := dyadicImaginaryPeriod_properties k
  have hn : 1+dyadicImaginaryPeriod k≠1 := by
    intro h;apply hk;apply injective_dyadicImaginaryPeriod
    simpa [dyadicImaginaryPeriod] using (add_eq_left.mp h)
  have H := tendsto_alternatingDirichlet (s:=1+dyadicImaginaryPeriod k) (by simp [hr])
  rwa [expZeta_half_eq_riemann hn,show 1-(1+dyadicImaginaryPeriod k)= -dyadicImaginaryPeriod k by ring,
    Complex.cpow_neg,hp,inv_one,sub_self,zero_mul,neg_zero] at H

/-- Infinitely many distinct zeros of the half-shifted Hurwitz zeta function
lie on the imaginary axis. -/
theorem infinite_hurwitzZeta_half_zeros :
    {s : ℂ | s.re=0 ∧ hurwitzZeta ((1/2:ℝ):UnitAddCircle) s=0}.Infinite := by
  apply (Set.infinite_range_of_injective injective_dyadicImaginaryPeriod).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨(dyadicImaginaryPeriod_properties k).1,hurwitzZeta_half_dyadic_zero k⟩

/-- Infinitely many points on Re s=1 are zeros of the alternating series,
with convergence in the actual natural order of summation. -/
theorem infinite_alternatingDirichlet_line_one :
    {s : ℂ | s.re=1 ∧ Tendsto (fun N : ℕ => ∑ n∈Finset.range N,(-1:ℂ)^n/((n:ℂ)+1)^s) atTop (𝓝 0)}.Infinite := by
  let f (n : ℕ) := 1+dyadicImaginaryPeriod ((n:ℤ)+1)
  have hf : Function.Injective f := by
    intro n m e
    have he := injective_dyadicImaginaryPeriod (add_left_cancel (show 1+dyadicImaginaryPeriod ((n:ℤ)+1)=
      1+dyadicImaginaryPeriod ((m:ℤ)+1) from e))
    exact_mod_cast add_right_cancel he
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨by simp [f,(dyadicImaginaryPeriod_properties _).1],alternatingDirichlet_dyadic_zero (by omega)⟩

end AnalyticNumberTheory.RiemannZeta
