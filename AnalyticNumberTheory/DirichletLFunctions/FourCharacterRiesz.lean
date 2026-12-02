import AnalyticNumberTheory.DirichletLFunctions.FourCharacterProduct
import AnalyticNumberTheory.DirichletSeries.PositiveRieszMeans

/-! # Quartic Riesz inversion of Goldfeld's four-character product -/

noncomputable section

open Complex Real Finset MeasureTheory
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DirichletLFunctions

variable {m n : ℕ}

/-- Goldfeld's quartic Mellin integral equals the finite fourth Riesz mean.
With the normalization 4!/(2π), its real part is at least (1−1/x)⁴.
The two original characters may have different, noncoprime moduli. -/
theorem goldfeld_quartic_riesz_mean [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hrχ : IsReal χ) (hrψ : IsReal ψ)
    {β x : ℝ} (hβ : 0≤β) (hx : 1≤x) :
    let a := fourCharacterCoeff χ ψ (characterProduct ℂ m n (χ,ψ))
    let line := fun v : ℝ =>
      let w := (2:ℂ)+(v:ℂ)*I
      fourCharacterLProduct χ ψ ((β:ℂ)+w)*(x:ℂ)^w/rieszDenom 4 w
    Integrable line ∧
      (24/(2*π:ℂ))*(∫ v : ℝ, line v)=∑ j∈Icc 1 ⌊x⌋₊,a j*(j:ℂ)^(-(β:ℂ))*(rieszCutoffWeight 4 x j:ℂ) ∧
      (1-1/x)^4≤((24/(2*π:ℂ))*(∫ v : ℝ, line v)).re := by
  intro a line
  obtain ⟨ha₁,hpos,hF⟩ := fourCharacterLProduct_series hrχ hrψ
  obtain ⟨hI,hS⟩ := translated_riesz_formula a (fourCharacterLProduct χ ψ) hF 4 (by norm_num) (ρ:=(β:ℂ)) hβ
    (zero_lt_one.trans_le hx)
  have he : ((4:ℕ).factorial:ℂ)=24 := by norm_num [Nat.factorial]
  rw [he] at hS
  exact ⟨hI,hS,(first_term_le_positive_riesz_sum a ha₁ (fun j => (hpos j).1) 4 β hx).trans_eq (congrArg Complex.re hS).symm⟩

end AnalyticNumberTheory.DirichletLFunctions
