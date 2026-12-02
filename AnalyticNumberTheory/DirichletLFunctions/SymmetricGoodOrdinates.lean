import AnalyticNumberTheory.DirichletLFunctions.SeparatedCharacterOrdinates
import AnalyticNumberTheory.DirichletLFunctions.ExplicitFormulaHeights

/-! # One sequence of good heights for both sides of a symmetric contour -/

noncomputable section

open Complex Real Set Filter

namespace AnalyticNumberTheory.DirichletLFunctions

/-- A strictly increasing sequence tending to infinity simultaneously gives
zero-free horizontal neighborhoods and squared-logarithm bounds on both lines ±tₙ.
The constants work for all primitive characters, including nonreal characters. -/
theorem exists_symmetric_good_ordinate_sequence :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∃ t : ℕ→ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ ∀ n : ℕ,
      t n ∈ Icc ((n:ℝ)+1/4) ((n:ℝ)+3/4) ∧
      (∀ s : ℂ, |abs s.im-t n| ≤ c/(1+Real.log ((q:ℝ)*((n:ℝ)+3))) → χ.LFunction s ≠ 0) ∧
      ∀ s : ℂ, |s.im|=t n → ‖logDeriv χ.LFunction s‖ ≤ C*Real.log ((q:ℝ)*(‖s‖+2))^2 := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_LFunction_on_separated_line
  let D := 4*(2*jensenUnitZeroDensityConst+1)
  have hD : 4 ≤ D := by dsimp [D]; linarith [jensenUnitZeroDensityConst_pos]
  have hD₀ : 0 < D := by linarith
  refine ⟨1/(2*D),A*(1+3*D),by positivity,by positivity,?_⟩
  intro q _ hq χ hp
  let L (n : ℕ) := 1+Real.log ((q:ℝ)*((n:ℝ)+3))
  let δ (n : ℕ) := 1/(D*L n)
  have hgap (n : ℕ) : ∃ t ∈ Icc ((n:ℝ)+1/4) ((n:ℝ)+3/4),
      ∀ ρ : CriticalStripZerosL χ, δ n ≤ |t-abs (ρ:ℂ).im| := by
    obtain ⟨t,ht,H⟩ := exists_LFunction_good_height (isPrimitive_ne_one hp hq) (A:=(n:ℝ)) (Nat.cast_nonneg _)
    exact ⟨t,ht,fun ρ => H _ ρ.property.1 ρ.property.2.1 ρ.property.2.2⟩
  choose t ht H using hgap
  have hm : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h₁ := (ht n).2
    have h₂ := (ht (n+1)).1
    push_cast at h₂
    linarith
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => show (n:ℝ)≤t n by linarith [(ht n).1])
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨t,hm,htop,?_⟩
  intro n
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hL : 1≤L n := by
    apply le_add_of_nonneg_right; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq₁ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hL₀ := zero_lt_one.trans_le hL
  have hd : 0<δ n := by dsimp only [δ]; positivity
  have hsm : δ n≤1/4 := by
    dsimp only [δ]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hD,mul_nonneg hD₀.le (sub_nonneg.mpr hL)]
  refine ⟨ht n,?_,?_⟩
  · intro s hs he
    have hnear : |abs s.im-t n|<δ n := by
      change _≤(1/(2*D))/L n at hs
      have hsmall : (1/(2*D))/L n=δ n/2 := by dsimp only [δ]; rw [div_div,div_div]; congr 1; ring
      linarith
    rcases (isPrimitive_LFunction_eq_zero_iff hp hq s).mp he with ⟨k,hk⟩|hz
    · have hi : s.im=0 := by simp [hk]
      rw [hi,abs_zero,zero_sub,abs_neg] at hnear
      linarith [le_abs_self (t n),(ht n).1,Nat.cast_nonneg (α:=ℝ) n]
    · rw [abs_sub_comm] at hnear
      exact (not_le.mpr hnear) (H n ⟨s,hz⟩)
  · intro s hs
    let X := (q:ℝ)*(‖s‖+2)
    have hX := (conductor_log_bounds hq (norm_nonneg s)).1
    change 1 ≤ Real.log X at hX
    have hXp : 0<X := by dsimp [X]; positivity
    have hhi : δ n≤|s.im| := by rw [hs]; linarith [(ht n).1,Nat.cast_nonneg (α:=ℝ) n]
    have hsep (ρ : CriticalStripZerosL χ) : δ n≤|s.im-(ρ:ℂ).im| := by
      have hh := H n ρ
      rw [←hs] at hh
      exact hh.trans (abs_abs_sub_abs_le_abs_sub ..)
    have hy := HA hq hp s hd hhi hsep
    have hN : (n:ℝ) ≤ ‖s‖ := by linarith [(ht n).1,Complex.abs_im_le_norm s]
    have harg : (q:ℝ)*((n:ℝ)+3) ≤ 2*X := by
      change _ ≤ 2*((q:ℝ)*(‖s‖+2))
      rw [show 2*((q:ℝ)*(‖s‖+2))=(q:ℝ)*(2*(‖s‖+2)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) (Nat.cast_nonneg _)
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num) hXp.ne'] at hlog
    have hL' : L n ≤ 3*Real.log X := by dsimp only [L]; linarith [Real.log_two_lt_d9]
    have hi : (δ n)⁻¹=D*L n := by simp [δ]
    have hcoef : 1+(δ n)⁻¹ ≤ (1+3*D)*Real.log X := by
      rw [hi]
      exact (add_le_add hX (mul_le_mul_of_nonneg_left hL' hD₀.le)).trans_eq (by ring)
    change ‖logDeriv χ.LFunction s‖ ≤ A*(1+3*D)*Real.log X^2
    calc _ ≤ A*(1+(δ n)⁻¹)*Real.log X := hy
         _ ≤ A*((1+3*D)*Real.log X)*Real.log X := by
           exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hA.le) (zero_le_one.trans hX)
         _ = _ := by ring

end AnalyticNumberTheory.DirichletLFunctions
