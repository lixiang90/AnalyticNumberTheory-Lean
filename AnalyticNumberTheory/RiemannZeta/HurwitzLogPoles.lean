import AnalyticNumberTheory.RiemannZeta.HurwitzKernelResidues
import AnalyticNumberTheory.RiemannZeta.HurwitzKernelOuterCircles

/-! # The Hurwitz poles between two lifted circles -/

noncomputable section
open Complex Real Set Finset
open scoped Classical
namespace AnalyticNumberTheory.RiemannZeta

/-- Height of the (n+1)st period in the upper half-plane. -/
def hurwitzPoleHeight (n : ℕ) : ℝ := 2*π*((n:ℝ)+1)

theorem hurwitzPoleHeight_pos (n : ℕ) : 0<hurwitzPoleHeight n := by
  unfold hurwitzPoleHeight; positivity

/-- Logarithmic lift of the pole of height 2π(n+1) at a chosen argument. -/
def hurwitzLogPole (n : ℕ) (φ : ℝ) : ℂ := ⟨Real.log (hurwitzPoleHeight n),φ⟩

/-- Exponentiation puts the upper and lower rows of lifted points on opposite imaginary rays. -/
theorem exp_hurwitzLogPole (n : ℕ) :
    Complex.exp (hurwitzLogPole n (π/2))=(hurwitzPoleHeight n:ℂ)*I ∧
    Complex.exp (hurwitzLogPole n (3*π/2))= -(hurwitzPoleHeight n:ℂ)*I := by
  have h (φ : ℝ) : Complex.exp (hurwitzLogPole n φ)=(hurwitzPoleHeight n:ℂ)*Complex.exp ((φ:ℂ)*I) := by
    rw [show hurwitzLogPole n φ=(Real.log (hurwitzPoleHeight n):ℂ)+(φ:ℂ)*I from (Complex.re_add_im _).symm,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (hurwitzPoleHeight_pos n)]
  rw [h,h,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
  push_cast
  rw [show (3*(π:ℂ)/2)*I=π/2*I+π*I by ring,Complex.exp_add,
    Complex.exp_pi_div_two_mul_I,Complex.exp_pi_mul_I]
  exact ⟨rfl,by ring⟩

/-- The N upper and N lower logarithmic poles enclosed by the odd-pi circle. -/
def hurwitzLogPoleSet (N : ℕ) : Finset ℂ :=
  ((range N).image (fun n => hurwitzLogPole n (π/2))) ∪
    ((range N).image (fun n => hurwitzLogPole n (3*π/2)))

private theorem logPole_unique {w p : ℂ} (hw : w.im∈Icc 0 (2*π)) (hp : p.im∈Ioo 0 (2*π))
    (he : Complex.exp w=Complex.exp p) : w=p := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hm
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.intCast_im,Complex.intCast_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one] at hi
  norm_num at hi
  have hm₀ : m=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · have h₁ : (m:ℝ)≤ -1 := by exact_mod_cast (show m≤ -1 by omega)
      nlinarith only [hi,hw.1,hp.2,mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le]
    · have h₁ : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
      nlinarith only [hi,hw.2,hp.1,mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le]
  simpa only [hm₀,Int.cast_zero,zero_mul,add_zero] using hm

private theorem poleRows (n : ℕ) :
    hurwitzKernelPole (Int.ofNat (n+1))=Complex.exp (hurwitzLogPole n (π/2)) ∧
    hurwitzKernelPole (Int.negSucc n)=Complex.exp (hurwitzLogPole n (3*π/2)) := by
  rw [(exp_hurwitzLogPole n).1,(exp_hurwitzLogPole n).2]
  simp only [hurwitzKernelPole,hurwitzPoleHeight,Int.ofNat_eq_natCast,Int.cast_natCast,Int.cast_negSucc]
  push_cast
  constructor <;> ring

/-- A zero of the lifted denominator in one full closed turn is one of the two named rows. -/
theorem hurwitzLogPole_classification {w : ℂ} (hw : w.im∈Icc 0 (2*π))
    (hz : 1-Complex.exp (-Complex.exp w)=0) :
    ∃ n : ℕ, w=hurwitzLogPole n (π/2) ∨ w=hurwitzLogPole n (3*π/2) := by
  obtain ⟨m,hm⟩ := hurwitzKernel_denominator_eq_zero.mp hz
  rcases m with (z|n)|n
  · exfalso
    exact Complex.exp_ne_zero w (by simpa [hurwitzKernelPole] using hm)
  · exact ⟨n,Or.inl (logPole_unique hw ⟨by change 0<π/2;positivity,by change π/2<2*π;linarith [Real.pi_pos]⟩
      (hm.trans (poleRows n).1))⟩
  · exact ⟨n,Or.inr (logPole_unique hw ⟨by change 0<3*π/2;positivity,by change 3*π/2<2*π;linarith [Real.pi_pos]⟩
      (hm.trans (poleRows n).2))⟩

private theorem height_le_iff (n N : ℕ) : hurwitzPoleHeight n ≤ hurwitzOuterRadius N ↔ n<N := by
  have hh : hurwitzPoleHeight n=(2*(n:ℝ)+2)*π := by unfold hurwitzPoleHeight;ring
  rw [hh,hurwitzOuterRadius,mul_le_mul_iff_left₀ Real.pi_pos]
  constructor
  · intro h
    by_contra! h'
    have hr : (N:ℝ)≤n := by exact_mod_cast h'
    linarith
  · intro h
    have hr : (n:ℝ)+1≤N := by exact_mod_cast (show n+1≤N from h)
    linarith

/-- Exactly the N poles on each ray lie in the log rectangle with outer radius (2N+1)π.
Its horizontal sides contain no poles. -/
theorem hurwitzLogPoleSet_exact {N : ℕ} {w : ℂ} (him : w.im∈Icc 0 (2*π))
    (hre : w.re≤Real.log (hurwitzOuterRadius N)) :
    1-Complex.exp (-Complex.exp w)=0 ↔ w∈hurwitzLogPoleSet N := by
  constructor
  · intro h
    obtain ⟨n,h | h⟩ := hurwitzLogPole_classification him h <;> subst w
    all_goals
      have hn : n<N := (height_le_iff n N).mp ((Real.log_le_log_iff (hurwitzPoleHeight_pos n)
        (by unfold hurwitzOuterRadius;positivity)).mp hre)
    · exact mem_union_left _ (mem_image.mpr ⟨n,mem_range.mpr hn,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n,mem_range.mpr hn,rfl⟩)
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨n,_,rfl⟩ := mem_image.mp h
    · exact hurwitzKernel_denominator_eq_zero.mpr ⟨_,(poleRows n).1.symm⟩
    · exact hurwitzKernel_denominator_eq_zero.mpr ⟨_,(poleRows n).2.symm⟩

/-- Every enclosed pole is strictly interior when the inner radius is at most π. -/
theorem hurwitzLogPoleSet_interior {N : ℕ} {x : ℝ} (hx : x≤Real.log π)
    {p : ℂ} (hp : p∈hurwitzLogPoleSet N) :
    p.re∈Ioo x (Real.log (hurwitzOuterRadius N)) ∧ p.im∈Ioo 0 (2*π) := by
  have hr (n : ℕ) (hn : n<N) : Real.log (hurwitzPoleHeight n)∈Ioo x (Real.log (hurwitzOuterRadius N)) := by
    have h₁ : π<hurwitzPoleHeight n := by
      unfold hurwitzPoleHeight
      nlinarith only [Real.pi_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) Real.pi_pos.le]
    have h₂ : hurwitzPoleHeight n<hurwitzOuterRadius N := by
      have h : (n:ℝ)+1≤N := by exact_mod_cast (show n+1≤N from hn)
      unfold hurwitzPoleHeight hurwitzOuterRadius
      nlinarith only [Real.pi_pos,mul_le_mul_of_nonneg_right h Real.pi_pos.le]
    exact ⟨hx.trans_lt (Real.log_lt_log Real.pi_pos h₁),Real.log_lt_log (hurwitzPoleHeight_pos n) h₂⟩
  rcases mem_union.mp hp with h|h <;> obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  · exact ⟨hr n (mem_range.mp hn),by change 0<π/2 ∧ π/2<2*π;constructor <;> linarith [Real.pi_pos]⟩
  · exact ⟨hr n (mem_range.mp hn),by change 0<3*π/2 ∧ 3*π/2<2*π;constructor <;> linarith [Real.pi_pos]⟩

end AnalyticNumberTheory.RiemannZeta
