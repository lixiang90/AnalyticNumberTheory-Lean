import AnalyticNumberTheory.PrimeDistribution.PageRegion
import AnalyticNumberTheory.DirichletLFunctions.QuadraticValueConstants

/-! # A modulus window with one excluded Page conductor -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- Outside multiples of d, the real zeros in a window of levels up to Q
stay at least c/(3 log Q) from one. -/
def PageRealZeroWindow (Q c : ℝ) (d : ℕ) : Prop :=
  ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ Q → ¬d ∣ q → ∀ {χ : DirichletCharacter ℂ q},
    χ ≠ 1 → ∀ {β : ℝ}, χ.LFunction (β : ℂ) = 0 → c/(3*Real.log Q) ≤ 1-β

/-- One exceptional conductor suffices for each prescribed modulus cutoff Q
independently of the later counting cutoff. The value zero means that there
is no positive multiple to exclude. -/
theorem exists_page_real_zero_window :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ {Q : ℝ}, 3 ≤ Q → ∃ d : ℕ,
      (d=0 ∨ ∃ χ : DirichletCharacter ℂ d, PageExceptionalCharacter Q c χ) ∧
        PageRealZeroWindow Q c d := by
  obtain ⟨c,hc,hc',HC⟩ := page_zeroFree_region
  refine ⟨c,hc,hc',?_⟩
  intro Q hQ
  obtain ⟨d,hd,Hd⟩ := HC (by linarith : 2 ≤ Q)
  refine ⟨d,hd,?_⟩
  intro q _ hq hnd χ hn β hz
  have hlog : 0 < Real.log ((Q+2)*2) := Real.log_pos (by linarith)
  have hdlog : Real.log ((Q+2)*2) ≤ 3*Real.log Q := by
    have h₁ : 4 ≤ Q^2 := by nlinarith [sq_nonneg (Q-3)]
    have h₂ : (Q+2)*2 ≤ Q^3 := by nlinarith only [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ Q),hQ]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < (Q+2)*2) h₂
  have hβ : β < 1-c/Real.log ((Q+2)*2) := by
    apply lt_of_not_ge
    intro h
    exact Hd hq hnd hn (s:=(β : ℂ)) (by simpa using h) hz
  exact (div_le_div_of_nonneg_left hc.le hlog hdlog).trans (by linarith)

/-- A Page exceptional conductor itself satisfies an explicit lower bound with
a fourth power of the iterated logarithm, whenever log(Q+2) is at least three. -/
theorem page_exceptional_conductor_lower_bound {Q c : ℝ} {d : ℕ} {χ : DirichletCharacter ℂ d}
    (he : PageExceptionalCharacter Q c χ) (hc : 0 < c) (hc' : c ≤ 1/4) (hQ : 3 ≤ Real.log (Q+2)) :
    (Real.log (Q+2))^2/((max 1 ((7776/Real.pi)*c))^2*(Real.log (Real.log (Q+2)))^4) ≤ d := by
  obtain ⟨hNZ,_,_,hp,hr,hn,β,hβ,hz⟩ := he
  let _ := hNZ
  have hdiv : c/Real.log (Q+2) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have H := exceptional_conductor_pi_lower_bound hr hn (by linarith [hβ.1] : 0 < β) hz hc hQ hβ.1
  rwa [show χ.conductor=d from hp] at H

/-- A window gap bounds the power of a real zero by the second exponential
x exp(-(c/3) log x/log Q). -/
theorem rpow_le_of_page_window_gap {Q c β x : ℝ} (hx : 1 ≤ x)
    (hgap : c/(3*Real.log Q) ≤ 1-β) :
    x^β ≤ x*Real.exp (-(c/3)*(Real.log x/Real.log Q)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have h := mul_le_mul_of_nonneg_right hgap (Real.log_nonneg hx)
  have he : c/(3*Real.log Q)*Real.log x = (c/3)*(Real.log x/Real.log Q) := by ring
  rw [he] at h
  rw [Real.rpow_def_of_pos hx₀]
  calc
    _ ≤ Real.exp (Real.log x+(-(c/3)*(Real.log x/Real.log Q))) :=
      Real.exp_le_exp.mpr (by linarith only [h])
    _ = _ := by rw [Real.exp_add,Real.exp_log hx₀]

end AnalyticNumberTheory.PrimeDistribution
