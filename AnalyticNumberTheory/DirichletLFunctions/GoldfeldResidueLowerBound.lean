import AnalyticNumberTheory.DirichletLFunctions.GoldfeldSignPoint
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldLineBounds

/-! # Lower bounds for the residue from Goldfeld's sign condition -/

noncomputable section
open Complex Real MeasureTheory
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DirichletLFunctions

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}

/-- For real characters the residue is the product of the three strictly positive real values at one. -/
theorem fourCharacterResidue_real (hχ : χ≠1) (hrχ : IsReal χ) (hψ : ψ≠1) (hrψ : IsReal ψ)
    (hη : characterProduct ℂ m n (χ,ψ)≠1) :
    let η := characterProduct ℂ m n (χ,ψ)
    fourCharacterResidue χ ψ =
      (((χ.LFunction 1).re*(ψ.LFunction 1).re*(η.LFunction 1).re:ℝ):ℂ) ∧
        0<(fourCharacterResidue χ ψ).re := by
  intro η
  have hrη := isReal_characterProduct hrχ hrψ
  have hf {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q} (hn : ξ≠1) (hr : IsReal ξ) :
      ξ.LFunction 1 = (((ξ.LFunction 1).re:ℝ):ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using LFunction_real_im_zero hn hr 1
  have he : fourCharacterResidue χ ψ = (((χ.LFunction 1).re*(ψ.LFunction 1).re*(η.LFunction 1).re:ℝ):ℂ) := by
    rw [ofReal_mul,ofReal_mul,←hf hχ hrχ,←hf hψ hrψ,←hf hη hrη]; rfl
  refine ⟨he,?_⟩
  rw [he,ofReal_re]
  exact mul_pos (mul_pos (LFunction_one_pos_of_isReal hχ hrχ) (LFunction_one_pos_of_isReal hψ hrψ))
    (LFunction_one_pos_of_isReal hη hrη)

/-- At a nonpositive sign point the first coefficient of the quartic Riesz mean
forces a lower bound for the sum of the shifted error and the pole contribution. -/
theorem goldfeld_residue_inequality {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}, χ≠1 → IsReal χ → ψ≠1 → IsReal ψ →
      characterProduct ℂ m n (χ,ψ)≠1 → ∀ {β x : ℝ}, 1/2≤β → β<1 → 2≤x →
      (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 →
      1/384 ≤ C*((m:ℝ)*n)^(1+ε)/((1-β)*x^β)+(fourCharacterResidue χ ψ).re*x^(1-β)/(24*(1-β)) := by
  obtain ⟨C,hC,H⟩ := goldfeld_quartic_left_error hε
  refine ⟨C,hC,?_⟩
  intro m n _ _ χ ψ hχ hrχ hψ hrψ hη β x hβ hβ' hx hsign
  let p := 1-β
  let R := ∫ t : ℝ, goldfeldQuarticIntegrand χ ψ β x ((2:ℂ)+t*I)
  let V := ∫ t : ℝ, goldfeldQuarticIntegrand χ ψ β x ((-β:ℝ)+t*I)
  let c := (2*(π:ℂ))
  let residue := (fourCharacterResidue χ ψ).re
  have hx₀ : 0<x := by linarith
  have hp : 0<p := sub_pos.mpr hβ'
  have hx₁ : 1≤x := by linarith
  obtain ⟨hI,_,hmean⟩ := goldfeld_quartic_riesz_mean hrχ hrψ (β:=β) (by linarith) hx₁
  obtain ⟨hV,herr⟩ := H hχ hψ hη hβ hβ' hx₀
  obtain ⟨_,_,htail⟩ := goldfeld_quartic_strip_tail (β:=β) hχ hψ hη hx₁
  have H' := goldfeld_quartic_contour_identity hχ hψ hη (by linarith only [hβ]) hβ' hx₀ hV hI htail
  have hc : ((1/2:ℝ)^4)≤(1-1/x)^4 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hx]
  change (1-1/x)^4≤((24/c)*R).re at hmean
  rw [show (24/c)*R=(24:ℂ)*(R/c) by ring] at hmean
  rw [show (24:ℂ)=((24:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul] at hmean
  have hR : 1/384≤(R/c).re := by linarith only [hc,hmean]
  have herr' := (Complex.re_le_norm (V/c)).trans herr
  have htcast : quarticRieszTail (p:ℂ)=((quarticRieszTail p:ℝ):ℂ) := by simp [quarticRieszTail]
  have hcprod : fourCharacterResidue χ ψ*(x:ℂ)^(p:ℂ)/((p:ℂ)*quarticRieszTail (p:ℂ)) =
      ((residue*x^p/(p*quarticRieszTail p):ℝ):ℂ) := by
    obtain ⟨he,_⟩ := fourCharacterResidue_real hχ hrχ hψ hrψ hη
    dsimp only [residue]; rw [he,ofReal_re,htcast,←ofReal_cpow hx₀.le]
    push_cast; rfl
  change (R-V)/c = fourCharacterLProduct χ ψ (β:ℂ)/24+
    fourCharacterResidue χ ψ*(x:ℂ)^(p:ℂ)/((p:ℂ)*quarticRieszTail (p:ℂ)) at H'
  rw [sub_div,hcprod] at H'
  have he := congrArg Complex.re H'
  simp only [sub_re,add_re,Complex.div_ofNat_re,ofReal_re] at he
  have hpos : 0≤residue*x^p := mul_nonneg (fourCharacterResidue_real hχ hrχ hψ hrψ hη).2.le (Real.rpow_nonneg hx₀.le _)
  have hdom : residue*x^p/(p*quarticRieszTail p)≤residue*x^p/(24*p) :=
    div_le_div_of_nonneg_left hpos (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left (quarticRieszTail_ge_factorial hp.le) hp.le])
  change _ ≤ C*((m:ℝ)*n)^(1+ε)/(p*x^β)+residue*x^p/(24*p)
  linarith only [hR,herr',he,hdom,hsign]

/-- Without an arithmetic lower bound for L(1,χ), the shifted error can be
absorbed whenever x^β dominates (mn)^(1+ε)/(1−β). -/
theorem goldfeld_residue_lower_of_large_power {ε : ℝ} (hε : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}, χ≠1 → IsReal χ → ψ≠1 → IsReal ψ →
      characterProduct ℂ m n (χ,ψ)≠1 → ∀ {β x : ℝ}, 1/2≤β → β<1 → 2≤x →
      (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 → A*((m:ℝ)*n)^(1+ε)/(1-β)≤x^β →
      1/32≤(fourCharacterResidue χ ψ).re*x^(1-β)/(1-β) := by
  obtain ⟨C,hC,H⟩ := goldfeld_residue_inequality hε
  refine ⟨768*C,by positivity,?_⟩
  intro m n _ _ χ ψ hχ hrχ hψ hrψ hη β x hβ hβ' hx hsign hx'
  have hp := sub_pos.mpr hβ'
  have hpow := Real.rpow_pos_of_pos (by linarith only [hx] : 0<x) β
  have he : C*((m:ℝ)*n)^(1+ε)/((1-β)*x^β) ≤ 1/768 := by
    rw [div_le_iff₀ (mul_pos hp hpow)]
    have hh := (div_le_iff₀ hp).mp hx'
    linarith only [hh,mul_comm (x^β) (1-β)]
  have HH := H hχ hrχ hψ hrψ hη hβ hβ' hx hsign
  rw [show (fourCharacterResidue χ ψ).re*x^(1-β)/(24*(1-β)) =
    ((fourCharacterResidue χ ψ).re*x^(1-β)/(1-β))/24 by rw [div_div,mul_comm (1-β) 24]] at HH
  linarith

end AnalyticNumberTheory.DirichletLFunctions
