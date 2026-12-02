import AnalyticNumberTheory.DirichletLFunctions.FourCharacterCoefficients
import AnalyticNumberTheory.DirichletLFunctions.CoprimeCharacterFactors

/-! # The four-character product at the original moduli -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.DirichletLFunctions

variable {m n : ℕ}

/-- The pointwise product at level mn of two real characters is real. -/
theorem isReal_characterProduct {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}
    (hrχ : IsReal χ) (hrψ : IsReal ψ) : IsReal (characterProduct ℂ m n (χ,ψ)) := by
  rw [isReal_iff_sq_eq_one,←map_pow]
  have hp : (χ,ψ)^2=1 := Prod.ext ((isReal_iff_sq_eq_one χ).mp hrχ) ((isReal_iff_sq_eq_one ψ).mp hrψ)
  rw [hp,map_one]

/-- The original two L-functions retain their respective levels, while the
third character at level mn is their pointwise product. -/
def fourCharacterLProduct [NeZero m] [NeZero n] (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ n) (s : ℂ) : ℂ :=
  riemannZeta s*(χ.LFunction s*ψ.LFunction s*(characterProduct ℂ m n (χ,ψ)).LFunction s)

/-- The series for the product at distinct levels converges absolutely and has nonnegative real coefficients. -/
theorem fourCharacterLProduct_series [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hrχ : IsReal χ) (hrψ : IsReal ψ) :
    let a := fourCharacterCoeff χ ψ (characterProduct ℂ m n (χ,ψ))
    a 1=1 ∧ (∀ j : ℕ, 0≤(a j).re ∧ (a j).im=0) ∧
      ∀ {s : ℂ}, 1<s.re → LSeriesSummable a s ∧ LSeries a s=fourCharacterLProduct χ ψ s := by
  let η := characterProduct ℂ m n (χ,ψ)
  have hr := isReal_characterProduct hrχ hrψ
  have hmul (j : ℕ) : η j=χ j*ψ j := by simpa only [Int.cast_natCast] using characterProduct_int χ ψ (j:ℤ)
  exact ⟨fourCharacterCoeff_one hrχ hrψ hr,fourCharacterCoeff_nonneg_real hrχ hrψ hr hmul,
    fun hs => ⟨fourCharacterCoeff_summable χ ψ η hs,(fourCharacterCoeff_LSeries_eq hrχ hrψ hr hs).symm⟩⟩

end AnalyticNumberTheory.DirichletLFunctions
