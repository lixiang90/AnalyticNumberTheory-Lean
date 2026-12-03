import AnalyticNumberTheory.AnalyticTools.LipschitzRegularPart
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFourier

/-! # The two periodic zeta series at the boundary of the Lipschitz formula -/

noncomputable section
open Complex Real Filter Set HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

private theorem radial_cpow (x : ℝ) (hx : 0<x) (w s : ℂ) :
    ((x:ℂ)*w)^(-s)=(x:ℂ)^(-s)*w^(-s) := by
  apply Complex.mul_cpow
  rw [Complex.arg_ofReal_of_nonneg hx.le,zero_add]
  exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

private theorem regular_modes (a : ℝ) (s : ℂ) (n : ℕ) :
    lipschitzRegularTerm a s 0 ((n:ℤ)+1)=Complex.exp (-(π:ℂ)*I*s/2)*hurwitzTwistedTerm a s n ∧
    lipschitzRegularTerm a s 0 (-((n:ℤ)+1))=Complex.exp ((π:ℂ)*I*s/2)*hurwitzTwistedTerm (-a) s n := by
  have hn : (n:ℤ)+1≠0 := by omega
  have hp : 0<(n:ℝ)+1 := by positivity
  have h₁ := radial_cpow _ hp I s
  have h₂ := radial_cpow _ hp (-I) s
  push_cast at h₁ h₂
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I,
    show ((π:ℂ)/2)*I*(-s)= -(π:ℂ)*I*s/2 by ring] at h₁
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I,
    show -((π:ℂ)/2)*I*(-s)=(π:ℂ)*I*s/2 by ring] at h₂
  simp only [lipschitzRegularTerm,ite_eq_right hn,ite_eq_right (neg_ne_zero.mpr hn),Int.cast_add,
    Int.cast_natCast,Int.cast_one,Int.cast_neg,zero_add,hurwitzTwistedTerm,Complex.ofReal_neg]
  rw [h₁,show -((n:ℂ)+1)*I=((n:ℂ)+1)*(-I) by ring,h₂,Complex.cpow_neg]
  rw [show 2*(π:ℂ)*I*((n:ℂ)+1)*(a:ℂ)=2*π*I*(a:ℂ)*((n:ℂ)+1) by ring,
    show 2*(π:ℂ)*I*(-((n:ℂ)+1))*(a:ℂ)=2*π*I*(-(a:ℂ))*((n:ℂ)+1) by ring]
  constructor <;> ring

/-- At the origin, opposite nonzero modes give the two periodic zeta functions
with their principal-branch phases. Both series converge absolutely for Re s > 1. -/
theorem lipschitzRegularPart_zero (a : ℝ) {s : ℂ} (hs : 1<s.re) :
    lipschitzRegularPart a s 0=Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+
      Complex.exp ((π:ℂ)*I*s/2)*expZeta (-(a:UnitAddCircle)) s := by
  have h₁ := ((hasSum_hurwitzTwistedTerm a hs).mul_left (Complex.exp (-(π:ℂ)*I*s/2))).congr_fun
    (fun n => (regular_modes a s n).1)
  have h₂ := ((hasSum_hurwitzTwistedTerm (-a) hs).mul_left (Complex.exp ((π:ℂ)*I*s/2))).congr_fun
    (fun n => (regular_modes a s n).2)
  have h := HasSum.of_add_one_of_neg_add_one (f:=lipschitzRegularTerm a s 0) h₁ h₂
  have h₀ : lipschitzRegularTerm a s 0 0=0 := by simp [lipschitzRegularTerm]
  simpa only [lipschitzRegularPart,h₀,add_zero,AddCircle.coe_neg] using h.tsum_eq

/-- Along the positive real axis, subtracting the singular mode gives a genuine
boundary limit of the entire lattice row. -/
theorem tendsto_lipschitz_row_sub_singular (a : ℝ) {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun x : ℝ => (∑' n : ℤ,Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))/((x:ℂ)+(n:ℂ)*I)^s)-
      (x:ℂ)^(-s)) (𝓝[>] 0) (𝓝 (Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+
        Complex.exp ((π:ℂ)*I*s/2)*expZeta (-(a:UnitAddCircle)) s)) := by
  rw [←lipschitzRegularPart_zero a hs]
  have hc := (analyticAt_lipschitzRegularPart a hs (z:=0) (by norm_num)).continuousAt
  have H : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply (hc.tendsto.comp H).congr
  intro x
  rw [lipschitz_row_eq_singular_add_regular a _ hs]
  simp

end AnalyticNumberTheory.RiemannZeta
