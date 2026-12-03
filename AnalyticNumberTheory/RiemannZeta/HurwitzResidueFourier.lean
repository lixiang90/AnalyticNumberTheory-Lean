import AnalyticNumberTheory.RiemannZeta.HurwitzHankelResidueSum

/-! # Summing the two rows of Hurwitz residues by periodic Dirichlet series -/

noncomputable section
open Set Real Complex Finset Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The positive-frequency Fourier coefficient, indexed from the first integer n+1. -/
def hurwitzTwistedTerm (a : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (2*π*I*(a:ℂ)*((n:ℂ)+1))/((n:ℂ)+1)^s

/-- The positive-index exponential Dirichlet series converges absolutely in Re s > 1
and sums to the periodic zeta function. -/
theorem hasSum_hurwitzTwistedTerm (a : ℝ) {s : ℂ} (hs : 1<s.re) :
    HasSum (hurwitzTwistedTerm a s) (expZeta a s) := by
  have H := hasSum_expZeta_of_one_lt_re a hs
  rw [←hasSum_nat_add_iff' 1] at H
  have hs₀ : s≠0 := by intro he;subst s;norm_num at hs
  unfold hurwitzTwistedTerm
  simpa only [sum_range_one,Nat.cast_zero,Complex.zero_cpow hs₀,div_zero,
    sub_zero,Nat.cast_add,Nat.cast_one] using H

/-- The common radial power and the phase of a row of poles. -/
def hurwitzRowFactor (s : ℂ) (φ : ℝ) : ℂ :=
  (2*(π:ℂ))^(-s)*Complex.exp (-s*((φ:ℂ)*I))

private theorem logPole_power (s : ℂ) (n : ℕ) (φ : ℝ) :
    Complex.exp (-s*hurwitzLogPole n φ)=hurwitzRowFactor s φ/((n:ℂ)+1)^s := by
  have hπ : (0:ℝ)<2*π := by positivity
  have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hb : (2*(π:ℂ))≠0 := by exact_mod_cast hπ.ne'
  have hn' : (n:ℂ)+1≠0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (2*(π:ℂ))=(Real.log (2*π):ℂ) := by
    simpa using (Complex.ofReal_log hπ.le).symm
  have hlog' : Complex.log ((n:ℂ)+1)=(Real.log ((n:ℝ)+1):ℂ) := by
    simpa using (Complex.ofReal_log hn.le).symm
  have hp : hurwitzLogPole n φ=(Real.log (2*π):ℂ)+(Real.log ((n:ℝ)+1):ℂ)+(φ:ℂ)*I := by
    rw [←Complex.ofReal_add,←Real.log_mul hπ.ne' hn.ne']
    exact (Complex.re_add_im _).symm
  rw [hurwitzRowFactor,Complex.cpow_def_of_ne_zero hb,Complex.cpow_def_of_ne_zero hn',hlog,hlog',
    ←Complex.exp_add,←Complex.exp_sub,hp]
  congr 1;ring

/-- The upper row has twist -a, while the lower row has twist a and argument 3π/2. -/
theorem hurwitzLogResidue_fourier_terms (a : ℝ) (s : ℂ) (n : ℕ) :
    hurwitzLogResidue a (1-s) (hurwitzLogPole n (π/2)) =
      hurwitzRowFactor s (π/2)*hurwitzTwistedTerm (-a) s n ∧
    hurwitzLogResidue a (1-s) (hurwitzLogPole n (3*π/2)) =
      hurwitzRowFactor s (3*π/2)*hurwitzTwistedTerm a s n := by
  have h (φ : ℝ) : hurwitzLogResidue a (1-s) (hurwitzLogPole n φ) =
      (hurwitzRowFactor s φ/((n:ℂ)+1)^s)*Complex.exp (-(a:ℂ)*Complex.exp (hurwitzLogPole n φ)) := by
    rw [hurwitzLogResidue,show 1-s-1= -s by ring,sub_eq_add_neg,Complex.exp_add,logPole_power,neg_mul]
  rw [h,h,(exp_hurwitzLogPole n).1,(exp_hurwitzLogPole n).2,hurwitzTwistedTerm,hurwitzTwistedTerm]
  unfold hurwitzPoleHeight
  push_cast
  have hu : -(a:ℂ)*(2*π*((n:ℂ)+1)*I)=2*π*I*(-(a:ℂ))*((n:ℂ)+1) := by ring
  have hl : -(a:ℂ)*(-(2*π*((n:ℂ)+1))*I)=2*π*I*(a:ℂ)*((n:ℂ)+1) := by ring
  rw [hu,hl];constructor <;> ring

/-- Absolute summation of each individual row of the expanding contour. -/
theorem hasSum_hurwitzLogResidue_rows (a : ℝ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n => hurwitzLogResidue a (1-s) (hurwitzLogPole n (π/2)))
      (hurwitzRowFactor s (π/2)*expZeta (-(a:ℝ)) s) ∧
    HasSum (fun n => hurwitzLogResidue a (1-s) (hurwitzLogPole n (3*π/2)))
      (hurwitzRowFactor s (3*π/2)*expZeta a s) :=
  ⟨((hasSum_hurwitzTwistedTerm (-a) hs).mul_left _).congr_fun
      (fun n => (hurwitzLogResidue_fourier_terms a s n).1),
    ((hasSum_hurwitzTwistedTerm a hs).mul_left _).congr_fun
      (fun n => (hurwitzLogResidue_fourier_terms a s n).2)⟩

/-- The original contour equals minus 2πi times the two periodic zeta series with
the phases prescribed by the continuous logarithm. -/
theorem hurwitzHankel_eq_expZeta_rows {a x : ℝ} (ha : a∈Ioc (0:ℝ) 1) (hx : x<Real.log π)
    {s : ℂ} (hs : 1<s.re) :
    hurwitzHankel a x (1-s)= -(2*π*I)*
      (hurwitzRowFactor s (π/2)*expZeta (-(a:ℝ)) s+hurwitzRowFactor s (3*π/2)*expZeta a s) := by
  obtain ⟨hu,hl⟩ := hasSum_hurwitzLogResidue_rows a hs
  have H := tendsto_hurwitzLogResidue_sum ha hx (s:=1-s) (by simpa using sub_neg.mpr hs)
  have he := (hu.tendsto_sum_nat.add hl.tendsto_sum_nat).const_mul (2*π*I)
  simp_rw [sum_hurwitzLogPoleSet] at H
  have E := tendsto_nhds_unique H he
  linear_combination -E

end AnalyticNumberTheory.RiemannZeta
