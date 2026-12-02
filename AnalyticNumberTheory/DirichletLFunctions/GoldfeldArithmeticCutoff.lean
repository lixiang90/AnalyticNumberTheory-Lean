import AnalyticNumberTheory.DirichletLFunctions.GoldfeldResidueLowerBound
import AnalyticNumberTheory.DirichletLFunctions.InducedQuadraticValues

/-! # The arithmetic cutoff in Goldfeld's argument -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- The three real values at one give the effective residue estimate
mn λ ≥ (π/(12√2))³, even when the product character is imprimitive. -/
theorem fourCharacterResidue_arithmetic_lower {m n : ℕ} [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hχ : χ≠1) (hrχ : IsReal χ)
    (hψ : ψ≠1) (hrψ : IsReal ψ) (hη : characterProduct ℂ m n (χ,ψ)≠1) :
    (Real.pi/(12*Real.sqrt 2))^3≤((m:ℝ)*n)*(fourCharacterResidue χ ψ).re := by
  let η := characterProduct ℂ m n (χ,ψ)
  let a := Real.pi/(12*Real.sqrt 2)
  have ha : 0<a := by dsimp [a]; positivity
  have hm := real_character_value_pi_lower_bound hχ hrχ
  have hn := real_character_value_pi_lower_bound hψ hrψ
  have hmn := real_character_value_pi_lower_bound hη (isReal_characterProduct hrχ hrψ)
  obtain ⟨hr,_⟩ := fourCharacterResidue_real hχ hrχ hψ hrψ hη
  rw [hr,ofReal_re]
  calc a^3 = a*a*a := by ring
       _ ≤ (Real.sqrt m*(χ.LFunction 1).re)*(Real.sqrt n*(ψ.LFunction 1).re)*
           (Real.sqrt (m*n:ℕ)*(η.LFunction 1).re) :=
         mul_le_mul (mul_le_mul hm hn ha.le (ha.le.trans hm)) hmn ha.le (mul_nonneg (ha.le.trans hm) (ha.le.trans hn))
       _ = _ := by
         rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
         calc _ = ((Real.sqrt m*Real.sqrt m)*(Real.sqrt n*Real.sqrt n))*
                  ((χ.LFunction 1).re*(ψ.LFunction 1).re*(η.LFunction 1).re) := by ring
              _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m),Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- The arithmetic bound for real L-values absorbs the error relative to the
pole term as soon as x dominates (mn)^(2+ε), uniformly in the distance 1−β. -/
theorem goldfeld_residue_lower_at_arithmetic_cutoff {ε : ℝ} (hε : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}, χ≠1 → IsReal χ → ψ≠1 → IsReal ψ →
      characterProduct ℂ m n (χ,ψ)≠1 → ∀ {β x : ℝ}, 1/2≤β → β<1 → 2≤x →
      (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 → A*((m:ℝ)*n)^(2+ε)≤x →
      1/32≤(fourCharacterResidue χ ψ).re*x^(1-β)/(1-β) := by
  obtain ⟨C,hC,H⟩ := goldfeld_residue_inequality hε
  let a := (Real.pi/(12*Real.sqrt 2))^3
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨24*C/a,by positivity,?_⟩
  intro m n _ _ χ ψ hχ hrχ hψ hrψ hη β x hβ hβ' hx hsign hx'
  let Q := (m:ℝ)*n
  let p := 1-β
  let r := (fourCharacterResidue χ ψ).re
  have hp : 0<p := sub_pos.mpr hβ'
  have hQ : 0<Q := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n))
  have hx₀ : 0<x := by linarith
  have hpow := Real.rpow_pos_of_pos hx₀ β
  have hmain : a≤Q*r := fourCharacterResidue_arithmetic_lower hχ hrχ hψ hrψ hη
  have hQpow : Q^(2+ε)=Q*Q^(1+ε) := by rw [show (2:ℝ)+ε=1+(1+ε) by ring,Real.rpow_add hQ,Real.rpow_one]
  have hxc : 24*C*Q^(1+ε) ≤ r*x := by
    apply le_of_mul_le_mul_left (a:=Q) _ hQ
    change (24*C/a)*Q^(2+ε)≤x at hx'
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hx'
    calc Q*(24*C*Q^(1+ε)) = 24*C*Q^(2+ε) := by rw [hQpow]; ring
         _ ≤ x*a := hx'
         _ ≤ x*(Q*r) := mul_le_mul_of_nonneg_left hmain hx₀.le
         _ = _ := by ring
  have hxsplit : x^p*x^β=x := by rw [←Real.rpow_add hx₀,show p+β=1 by dsimp [p];ring,Real.rpow_one]
  have herr : C*Q^(1+ε)/(p*x^β)≤r*x^p/(24*p) := by
    rw [div_le_div_iff₀ (mul_pos hp hpow) (by positivity)]
    calc _ = (24*C*Q^(1+ε))*p := by ring
         _ ≤ (r*x)*p := mul_le_mul_of_nonneg_right hxc hp.le
         _ = (r*(x^p*x^β))*p := by rw [hxsplit]
         _ = _ := by ring
  have HH := H hχ hrχ hψ hrψ hη hβ hβ' hx hsign
  change 1/384≤C*Q^(1+ε)/(p*x^β)+r*x^p/(24*p) at HH
  have he : r*x^p/(24*p)=(r*x^p/p)/24 := by rw [div_div,mul_comm p 24]
  rw [he] at HH herr
  change 1/32≤r*x^p/p
  linarith

end AnalyticNumberTheory.DirichletLFunctions
