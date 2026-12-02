import AnalyticNumberTheory.PrimeDistribution.ZetaZeroDetector
import AnalyticNumberTheory.DirichletSeries.TranslatedRiesz
import AnalyticNumberTheory.DirichletSeries.Operations

/-!
# Riesz means of the mollified zeta function

A finite Möbius polynomial multiplied by zeta has a Dirichlet coefficient
which vanishes between 2 and the mollifier length. Riesz inversion then
turns a vertical integral into a compactly supported detector.
-/
noncomputable section
open Complex Real Finset MeasureTheory
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.PrimeDistribution

/-- The Möbius arithmetic function truncated at a natural cutoff. -/
def mobiusCutoff (X : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n≤X then (μ n:ℂ) else 0,by simp⟩

/-- The Dirichlet coefficient of ζ times the length-X Möbius polynomial. -/
def inghamDetectorCoeff (X : ℕ) : ArithmeticFunction ℂ :=
  mobiusCutoff X*(ζ : ArithmeticFunction ℂ)

theorem inghamDetectorCoeff_eq (X n : ℕ) :
    inghamDetectorCoeff X n = ∑ d∈n.divisors,if d≤X then (μ d:ℂ) else 0 := by
  rw [inghamDetectorCoeff,ArithmeticFunction.coe_mul_zeta_apply]; rfl

theorem inghamDetectorCoeff_small {X n : ℕ} (hn : n≤X) :
    inghamDetectorCoeff X n = if n=1 then 1 else 0 := by
  rw [←zetaDetectorCoeff_of_le hn,inghamDetectorCoeff_eq,zetaDetectorCoeff]
  refine sum_congr rfl fun d _ => ?_
  simp [(Nat.div_le_self ..).trans hn]

theorem norm_inghamDetectorCoeff (X n : ℕ) : ‖inghamDetectorCoeff X n‖≤n.divisors.card := by
  rw [inghamDetectorCoeff_eq]; apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _d∈n.divisors,(1:ℝ) := by
          apply sum_le_sum; intro d _; split_ifs; exact norm_moebius_complex_le d; simp
       _ = _ := by simp

theorem mobiusCutoff_term (X : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (mobiusCutoff X) s n = if n∈Icc 1 X then (μ n:ℂ)*(n:ℂ)^(-s) else 0 := by
  by_cases hn : n=0
  · subst n; simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,←Complex.cpow_neg]
  simp only [mem_Icc,show 1≤n from Nat.pos_of_ne_zero hn,true_and,mobiusCutoff,ArithmeticFunction.coe_mk,ite_mul,zero_mul]

private theorem mollified_series {X : ℕ} {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (inghamDetectorCoeff X) s ∧
    LSeries (inghamDetectorCoeff X) s = riemannZeta s*dirichletPoly (fun d => (μ d:ℂ)) X s := by
  have hm : LSeriesSummable (mobiusCutoff X) s := summable_of_ne_finset_zero (s:=Icc 1 X)
    (fun n hn => by rw [mobiusCutoff_term,ite_eq_right hn])
  have hζ : LSeriesSummable (ζ : ArithmeticFunction ℂ) s := by
    change LSeriesSummable (fun n : ℕ => (ζ : ArithmeticFunction ℂ) n) s
    simpa [ArithmeticFunction.natCoe_apply] using ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have he : LSeries (mobiusCutoff X) s=dirichletPoly (fun d => (μ d:ℂ)) X s := by
    rw [LSeries,tsum_eq_sum (s:=Icc 1 X) (fun n hn => by rw [mobiusCutoff_term,ite_eq_right hn])]
    exact sum_congr rfl (fun n hn => by rw [mobiusCutoff_term,ite_eq_left hn])
  have hz : LSeries (ζ : ArithmeticFunction ℂ) s=riemannZeta s := by
    change LSeries (fun n : ℕ => (ζ : ArithmeticFunction ℂ) n) s=_
    simpa [ArithmeticFunction.natCoe_apply] using ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  exact ⟨ArithmeticFunction.LSeriesSummable_mul hm hζ,(ArithmeticFunction.LSeries_mul' hm hζ).trans (by rw [he,hz,mul_comm])⟩

/-- Compactly supported Riesz weight on positive integers up to Y. -/
def inghamRieszWeight (k : ℕ) (Y : ℝ) (n : ℕ) : ℝ := (1-n/Y)^k

/-- Integrand on the absolutely convergent line with real part two. -/
def inghamRieszLine (X k : ℕ) (ρ : ℂ) (Y v : ℝ) : ℂ :=
  let w := (2:ℂ)+(v:ℂ)*I
  riemannZeta (ρ+w)*dirichletPoly (fun n => (μ n:ℂ)) X (ρ+w)*(Y:ℂ)^w/rieszDenom k w

/-- Riesz inversion after translating any absolutely convergent Dirichlet
series by a complex parameter. The resulting finite sum has a real weight. -/
theorem translated_riesz_inversion (c : ℕ → ℂ) (G : ℂ → ℂ)
    (hF : ∀ {s : ℂ}, 1<s.re → LSeriesSummable c s ∧ LSeries c s=G s)
    (k : ℕ) (hk : 1≤k) {ρ : ℂ} (hρ : 0≤ρ.re) {Y : ℝ} (hY : 0<Y) :
    let line := fun v : ℝ =>
      let w := (2:ℂ)+(v:ℂ)*I
      G (ρ+w)*(Y:ℂ)^w/rieszDenom k w
    Integrable line ∧ ((k.factorial:ℂ)/(2*π))*(∫ v : ℝ, line v) =
      ∑ n∈Icc 1 ⌊Y⌋₊,c n*(n:ℂ)^(-ρ)*(inghamRieszWeight k Y n:ℂ) :=
  translated_riesz_formula c G hF k hk hρ hY

/-- The right-hand Mellin integral of the mollified zeta function, with
a Riesz kernel of any positive integral order. The normalization cancels
the factorial in Riesz inversion. -/
theorem ingham_riesz_inversion (X k : ℕ) (hk : 1≤k) {ρ : ℂ} (hρ : 0≤ρ.re) {Y : ℝ} (hY : 0<Y) :
    Integrable (inghamRieszLine X k ρ Y) ∧
    ((k.factorial:ℂ)/(2*π))*(∫ v : ℝ, inghamRieszLine X k ρ Y v) =
      ∑ n∈Icc 1 ⌊Y⌋₊,inghamDetectorCoeff X n*(n:ℂ)^(-ρ)*(inghamRieszWeight k Y n:ℂ) :=
  translated_riesz_inversion (inghamDetectorCoeff X) _ (fun hs => mollified_series hs) k hk hρ hY

end AnalyticNumberTheory.PrimeDistribution
