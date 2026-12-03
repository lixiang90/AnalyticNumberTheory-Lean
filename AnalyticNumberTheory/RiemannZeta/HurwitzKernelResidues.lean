import AnalyticNumberTheory.RiemannZeta.HurwitzMellinKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SimplePoleQuotient

/-! # Residues of the exponential Hurwitz kernel and its logarithmic lift -/

noncomputable section
open Complex Real
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.RiemannZeta

/-- A lattice point 2πin in the plane of the Hurwitz kernel. -/
def hurwitzKernelPole (n : ℤ) : ℂ := n*(2*π*I)

/-- The geometric denominator vanishes precisely on the integer
lattice of imaginary periods. -/
theorem hurwitzKernel_denominator_eq_zero {z : ℂ} :
    1-Complex.exp (-z)=0 ↔ ∃ n : ℤ, z=hurwitzKernelPole n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
    exact ⟨-n,by simp only [hurwitzKernelPole,Int.cast_neg,neg_mul];linear_combination -hn⟩
  · rintro ⟨n,rfl⟩
    simp [hurwitzKernelPole,Complex.exp_neg,Complex.exp_int_mul_two_pi_mul_I]

/-- The pole 2πin has residue exp(-2πina). -/
theorem hurwitzMellinKernel_principal_part (a : ℝ) (n : ℤ) :
    HasSimplePrincipalPartAt (hurwitzMellinKernel a) (hurwitzKernelPole n)
      (Complex.exp (-(a:ℂ)*hurwitzKernelPole n)) := by
  let p := hurwitzKernelPole n
  have hz : 1-Complex.exp (-p)=0 := hurwitzKernel_denominator_eq_zero.mpr ⟨n,rfl⟩
  have hExp : Complex.exp (-p)=1 := (sub_eq_zero.mp hz).symm
  have hd : HasDerivAt (fun z : ℂ => 1-Complex.exp (-z)) 1 p := by
    simpa only [Pi.neg_apply,id_eq,hExp,mul_neg_one,neg_neg] using (((hasDerivAt_id p).neg.cexp).const_sub (1:ℂ))
  change HasSimplePrincipalPartAt (fun z : ℂ => Complex.exp (-(a:ℂ)*z)/(1-Complex.exp (-z))) p (Complex.exp (-(a:ℂ)*p))
  simpa only [div_one] using hasSimplePrincipalPartAt_quotient
    (f:=fun z : ℂ => Complex.exp (-(a:ℂ)*z)) (g:=fun z : ℂ => 1-Complex.exp (-z)) (by fun_prop) (by fun_prop) hz hd one_ne_zero

/-- On the logarithm plane the Hankel integrand is a single-valued
meromorphic function of w. -/
def hurwitzLogKernel (a : ℝ) (s w : ℂ) : ℂ :=
  Complex.exp (s*w)*hurwitzMellinKernel a (Complex.exp w)

/-- If exp(w) is a period of the geometric denominator, the residue
of the logarithm-plane integrand is exp((s-1)w-a exp(w)). -/
theorem hurwitzLogKernel_principal_part (a : ℝ) (s w : ℂ) (hp : Complex.exp (-Complex.exp w)=1) :
    HasSimplePrincipalPartAt (hurwitzLogKernel a s) w
      (Complex.exp ((s-1)*w-(a:ℂ)*Complex.exp w)) := by
  let g := fun u : ℂ => 1-Complex.exp (-Complex.exp u)
  let f := fun u : ℂ => Complex.exp (s*u)*Complex.exp (-(a:ℂ)*Complex.exp u)
  have hg : HasDerivAt g (Complex.exp w) w := by
    simpa only [g,Pi.neg_apply,hp,one_mul,neg_neg] using (((Complex.hasDerivAt_exp w).neg.cexp).const_sub (1:ℂ))
  have h := hasSimplePrincipalPartAt_quotient (f:=f) (by dsimp only [f];fun_prop)
    (by dsimp only [g];fun_prop) (by simp [g,hp]) hg (Complex.exp_ne_zero w)
  have hfun : (fun u => f u/g u)=hurwitzLogKernel a s := by
    funext u;dsimp only [f,g,hurwitzLogKernel,hurwitzMellinKernel];ring
  have hres : f w/Complex.exp w=Complex.exp ((s-1)*w-(a:ℂ)*Complex.exp w) := by
    rw [show (s-1)*w-(a:ℂ)*Complex.exp w = s*w+ (-(a:ℂ)*Complex.exp w)-w by ring,Complex.exp_sub,Complex.exp_add]
  rwa [hfun,hres] at h

end AnalyticNumberTheory.RiemannZeta
