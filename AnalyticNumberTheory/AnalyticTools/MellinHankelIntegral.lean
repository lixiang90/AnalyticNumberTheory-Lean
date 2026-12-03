import AnalyticNumberTheory.AnalyticTools.HankelMellin
import AnalyticNumberTheory.AnalyticTools.MellinTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Normalized Hankel contours for Mellin kernels regular at the origin -/

noncomputable section
open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- The normalized circle plus both banks of a Hankel contour, rotated to the
negative real cut. The logarithmic circle radius is X. -/
def mellinHankelIntegral (K : ℂ→ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  (hankelMellinArc K s X+(Complex.exp (s*(2*π*I))-1)*
    ∫ t : ℝ in Ioi (Real.exp X),K t*(t:ℂ)^(s-1))/
    (2*π*I*Complex.exp ((π:ℂ)*s*I))

/-- The jump of a complex power across its cut expressed in terms of sine. -/
theorem hankelMonodromy_eq_sine (s : ℂ) :
    Complex.exp (s*(2*π*I))-1=2*I*Complex.exp ((π:ℂ)*s*I)*Complex.sin ((π:ℂ)*s) := by
  let z := (π:ℂ)*s*I
  have he := Complex.exp_ne_zero z
  rw [show s*(2*π*I)=z+z by dsimp only [z];ring,Complex.exp_add,Complex.sin,
    show -((π:ℂ)*s)*I= -z by dsimp only [z];ring,Complex.exp_neg]
  change Complex.exp z*Complex.exp z-1=2*I*Complex.exp z*((((Complex.exp z)⁻¹-Complex.exp z)*I)/2)
  calc
    _ = -I^2*(Complex.exp z*Complex.exp z-1) := by rw [I_sq];ring
    _ = _ := by field_simp [he];ring

/-- An exponentially decaying tail and continuity on the circle make the
normalized Hankel integral entire in its weight. -/
theorem differentiable_mellinHankelIntegral {K : ℂ→ℂ} {X a : ℝ} (ha : 0<a)
    (hcircle : ∀ w : ℂ,‖w‖=Real.exp X → ContinuousAt K w)
    (hray : ContinuousOn (fun t : ℝ => K t) (Ici (Real.exp X)))
    (hdec : (fun t : ℝ => K t)=O[atTop] fun t => Real.exp (-a*t)) :
    Differentiable ℂ (mellinHankelIntegral K X) := by
  have hA := differentiable_hankelMellinArc K X hcircle
  have hT := differentiable_mellinTail ha (Real.exp_pos X) hray hdec
  have hB : Differentiable ℂ (fun s : ℂ => Complex.exp (s*(2*π*I))-1) := by fun_prop
  have hD : Differentiable ℂ (fun s : ℂ => 2*π*I*Complex.exp ((π:ℂ)*s*I)) := by fun_prop
  have hn (s : ℂ) : 2*π*I*Complex.exp ((π:ℂ)*s*I)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.exp_ne_zero _)
  intro s
  exact ((hA s).add ((hB s).mul (hT s))).div (hD s) (hn s)

/-- A kernel bounded on the punctured disk permits the contour to shrink on
Re s>0. Its normalized value is sin(πs)/π times its genuine Mellin transform. -/
theorem mellinHankelIntegral_eq_sine_mul_mellin {K : ℂ→ℂ} {X C : ℝ} {s : ℂ} (hs : 0<s.re)
    (hK : ∀ w : ℂ,0<‖w‖ → ‖w‖≤Real.exp X → DifferentiableAt ℂ K w)
    (hb : ∀ w : ℂ,0<‖w‖ → ‖w‖≤Real.exp X → ‖K w‖≤C)
    (hi : MellinConvergent (fun t : ℝ => K t) s) :
    mellinHankelIntegral K X s=Complex.sin ((π:ℂ)*s)/(π:ℂ)*mellin (fun t : ℝ => K t) s := by
  have hI : IntegrableOn (fun t : ℝ => K t*(t:ℂ)^(s-1)) (Ioi 0) := by
    simpa only [MellinConvergent,smul_eq_mul,mul_comm] using hi
  have h₁ := hI.mono_set (show Ioc 0 (Real.exp X)⊆Ioi 0 from fun _ ht => ht.1)
  have h₂ := hI.mono_set (Ioi_subset_Ioi (Real.exp_pos X).le)
  have harc := hankelMellinArc_eq_of_order (K:=K) (C:=C) hs hK (fun w hw hx => by simpa using hb w hw hx) h₁
  have hf : mellin (fun t : ℝ => K t) s=(∫ t in Ioc (0:ℝ) (Real.exp X),K t*(t:ℂ)^(s-1))+
      ∫ t in Ioi (Real.exp X),K t*(t:ℂ)^(s-1) := by
    simp only [mellin,smul_eq_mul,mul_comm]
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
    · rw [Ioc_union_Ioi_eq_Ioi (Real.exp_pos X).le]
    · simpa only [mul_comm] using h₁
    · simpa only [mul_comm] using h₂
  rw [mellinHankelIntegral,harc,intervalIntegral.integral_of_le (Real.exp_pos X).le,←mul_add,←hf,hankelMonodromy_eq_sine]
  field_simp [Complex.exp_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]

end AnalyticNumberTheory.AnalyticTools
