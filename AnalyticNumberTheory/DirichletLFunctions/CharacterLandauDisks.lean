import AnalyticNumberTheory.RiemannZeta.LittlewoodZeroFreeRegion
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # Landau's variable-radius zero estimate for Dirichlet L-functions -/

noncomputable section

open Complex Real Metric Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Hypotheses on a disk centered at 1+h+iy for Landau's estimate of L'/L. -/
def LFunctionDiskBound (χ : DirichletCharacter ℂ q) (h y R M : ℝ) : Prop :=
  let c := zetaZeroDiskCenter h y
  AnalyticOnNhd ℂ χ.LFunction (closedBall c R) ∧ χ.LFunction c ≠ 0 ∧
    ∀ w ∈ sphere c R, ‖χ.LFunction w/χ.LFunction c‖ ≤ M

/-- Strip growth between heights u−1 and 2u+1 bounds the two harmonic disks,
using the reciprocal Euler product at their centers. -/
theorem LFunction_disk_bound_of_harmonic_strip (χ : DirichletCharacter ℂ q) {R h u y G : ℝ}
    (hR : R ≤ 1/4) (hh : 0<h) (hh' : h≤1/4) (hu : 4≤u) (hy₁ : u≤|y|) (hy₂ : |y|≤2*u)
    (hg : ∀ z : ℂ, 1-R≤z.re → z.re≤2 → u-1≤|z.im| → |z.im|≤2*u+1 → ‖χ.LFunction z‖≤G) :
    LFunctionDiskBound χ h y R (G*(2/h)) := by
  let c := zetaZeroDiskCenter h y
  have hcr : c.re=1+h := by simp [c,zetaZeroDiskCenter]
  have hci : c.im=y := by simp [c,zetaZeroDiskCenter]
  have hrect {w : ℂ} (hw : w ∈ closedBall c R) :
      1-R≤w.re ∧ w.re≤2 ∧ u-1≤|w.im| ∧ |w.im|≤2*u+1 := by
    have hd : ‖w-c‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hw
    have hr := Complex.abs_re_le_norm (w-c)
    have hi := (Complex.abs_im_le_norm (w-c)).trans hd
    rw [Complex.sub_re,hcr] at hr
    rw [Complex.sub_im,hci] at hi
    obtain ⟨hl,hh₁⟩ := abs_le.mp (hr.trans hd)
    have ha := abs_sub_abs_le_abs_sub w.im y
    have hb := abs_sub_abs_le_abs_sub y w.im
    rw [abs_sub_comm y w.im] at hb
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hd : DifferentiableOn ℂ χ.LFunction {z : ℂ | z ≠ 1} := fun z hz =>
    (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  have hno : closedBall c R ⊆ {z : ℂ | z ≠ 1} := by
    intro w hw e
    have hl := (hrect hw).2.2.1
    rw [e,Complex.one_im,abs_zero] at hl
    linarith
  have hc : 1 < c.re := by rw [hcr]; linarith
  have hcn : c ≠ 1 := fun e => by rw [e,Complex.one_re] at hc; exact (lt_irrefl _ hc)
  refine ⟨(hd.analyticOnNhd isOpen_ne).mono hno,χ.LFunction_ne_zero_of_one_le_re (.inr hcn) hc.le,?_⟩
  intro w hw
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hrect (sphere_subset_closedBall hw)
  have hrec := norm_inv_LFunction_le_one_add_inv χ hc
  rw [hcr,add_sub_cancel_left] at hrec
  have hsize : 1+1/h ≤ 2/h := by
    rw [le_div_iff₀ hh,add_mul,one_mul,one_div_mul_cancel hh.ne']
    linarith
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_mul (hg w hw₁ hw₂ hw₃ hw₄) (hrec.trans hsize) (norm_nonneg _) ((norm_nonneg _).trans (hg w hw₁ hw₂ hw₃ hw₄))

/-- A common strip estimate around the first two harmonic heights gives the
boundary estimate 2G/h for each individual character, including the principal one. -/
theorem LFunction_disk_bound_of_strip_norm (χ : DirichletCharacter ℂ q) {R h u y G : ℝ}
    (hR : R ≤ 1/4) (hh : 0<h) (hh' : h≤1/4) (hu : 4≤u) (hy₁ : u≤|y|) (hy₂ : |y|≤2*u)
    (hg : ∀ z : ℂ, 1-R≤z.re → z.re≤2 → 3*u/4≤|z.im| → |z.im|≤3*(3*u/4) → ‖χ.LFunction z‖≤G) :
    LFunctionDiskBound χ h y R (G*(2/h)) :=
  LFunction_disk_bound_of_harmonic_strip χ hR hh hh' hu hy₁ hy₂
    fun z hz hz' hy hy' => hg z hz hz' (by linarith) (by linarith)

/-- A zero β+it and the 3,4,1 trigonometric inequality force a numerical
relation between β, the disk radius, and the upper bound on the boundary. -/
theorem LFunction_local_zero_inequality (χ : DirichletCharacter ℂ q) {h R M t β C : ℝ}
    (hh : 0<h) (hR : 0<R) (hβ : β<1) (hnear : 1+h-β≤R/2)
    (hz : χ.LFunction ((β:ℂ)+t*I)=0) (h₁ : LFunctionDiskBound χ h t R M)
    (h₂ : LFunctionDiskBound (χ^2) h (2*t) R M)
    (hpole : (-deriv riemannZeta ((1+h:ℝ):ℂ)/riemannZeta ((1+h:ℝ):ℂ)).re ≤ 1/h+C) :
    4/(1+h-β) ≤ 3/h+3*C+20/R*Real.log M := by
  let ρ : ℂ := (β:ℂ)+t*I
  let c := zetaZeroDiskCenter h
  have he : c t-ρ = ((1+h-β:ℝ):ℂ) := by dsimp [c,ρ,zetaZeroDiskCenter]; push_cast; ring
  have hmem : ρ ∈ closedBall (c t) (R/2) := by
    rw [mem_closedBall,dist_comm,dist_eq_norm,he,Complex.norm_of_nonneg (by linarith)]
    exact hnear
  have hleft (ψ : DirichletCharacter ℂ q) (y : ℝ) (w : ℂ) (_ : w ∈ closedBall (c y) (R/2)) (hw : ψ.LFunction w=0) :
      w.re ≤ (c y).re := by
    have hs : w.re ≤ 1 := le_of_not_gt fun hx => ψ.LFunction_ne_zero_of_one_le_re (.inr (fun e => by simp [e] at hx)) hx.le hw
    have hc : (c y).re=1+h := by simp [c,zetaZeroDiskCenter]
    linarith
  obtain ⟨ha,hn,hb⟩ := h₁
  obtain ⟨ha',hn',hb'⟩ := h₂
  have H := landau_neg_re_logDeriv_center_le_sub_zero hR ha hn hb (hleft χ t) hmem hz
  have H' := landau_neg_re_logDeriv_center_le hR ha' hn' hb' (hleft (χ^2) (2*t))
  have hiv : ((c t-ρ)⁻¹).re=1/(1+h-β) := by rw [he,← Complex.ofReal_inv,Complex.ofReal_re,one_div]
  change -(logDeriv χ.LFunction (c t)).re ≤ 4/R*Real.log M-((c t-ρ)⁻¹).re at H
  rw [hiv] at H
  have ht := three_four_one_neg_logDeriv_nonneg χ (show 1 < 1+h by linarith) t
  change 0 ≤ 3*(-deriv riemannZeta ((1+h:ℝ):ℂ)/riemannZeta ((1+h:ℝ):ℂ)).re+
    4*(-deriv χ.LFunction (c t)/χ.LFunction (c t)).re+
    (-deriv (χ^2).LFunction (c (2*t))/(χ^2).LFunction (c (2*t))).re at ht
  simp only [neg_div,Complex.neg_re,← logDeriv_apply] at ht hpole
  change -(logDeriv (χ^2).LFunction (c (2*t))).re ≤ 4/R*Real.log M at H'
  calc
    4/(1+h-β) = 4*(1/(1+h-β)) := by ring
    _ ≤ 3*(1/h+C)+5*(4/R*Real.log M) := by linarith only [H,H',hpole,ht]
    _ = _ := by ring

end AnalyticNumberTheory.DirichletLFunctions
