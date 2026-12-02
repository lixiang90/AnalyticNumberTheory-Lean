import AnalyticNumberTheory.DirichletLFunctions.GrowthZeroFreeAtHeight

/-! # General zero-free regions deduced from primitive strip growth -/

noncomputable section

open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- A high-ordinate region extends to all heights if its denominator
dominates log(2q). The classical region controls the possible real zero. -/
theorem zero_free_region_of_high_ordinate_bound (D : ℕ → ℝ → ℝ) {d T : ℝ}
    (hd : 0<d) (hT : 0≤T)
    (hden : ∀ {q : ℕ} {t : ℝ}, 0<q → 0≤t → Real.log (2*(q:ℝ))≤D q t)
    (high : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      T≤|s.im| → 1-d/D q |s.im|≤s.re → χ.LFunction s≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ≠1 ∨ s≠1) → 1-c/D q |s.im|≤s.re → χ.LFunction s=0 →
        IsReal χ ∧ χ≠1 ∧ s.im=0 ∧ s.re<1 ∧ analyticOrderNatAt χ.LFunction s=1 ∧
          ∀ β : ℝ, 1-c/D q 0≤β → χ.LFunction (β:ℂ)=0 → β=s.re := by
  obtain ⟨a,ha,low⟩ := zeroFreeRegion
  let L := Real.log 2
  let K := 1+Real.log (T+2)/L
  have hL : 0<L := Real.log_pos (by norm_num)
  have hlogT : 0≤Real.log (T+2) := Real.log_nonneg (by linarith)
  have hK : 0<K := by dsimp only [K]; positivity
  let c := min d (a/K)
  have hc : 0<c := lt_min hd (div_pos ha hK)
  have hcK : c*K≤a := (le_div_iff₀ hK).mp (min_le_right ..)
  have hlow {q : ℕ} [NeZero q] {t : ℝ} (ht : 0≤t) (ht' : t≤T) :
      c/D q t≤a/Real.log ((q:ℝ)*(t+2)) := by
    have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
    have hD := hden (NeZero.pos q) ht
    have hLD : L≤D q t := (Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤2*q)).trans hD
    have hDp := hL.trans_le hLD
    have hlo : 0<Real.log ((q:ℝ)*(t+2)) := Real.log_pos (by nlinarith only [hq,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) ht])
    have h₁ := (Real.log_le_log (zero_lt_one.trans_le hq) (by linarith : (q:ℝ)≤2*q)).trans hD
    have h₂ := Real.log_le_log (by positivity : 0<t+2) (show t+2≤T+2 by linarith)
    have hb : Real.log ((q:ℝ)*(t+2)) ≤ K*D q t := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hLD (div_nonneg hlogT hL.le)
      rw [div_mul_cancel₀ _ hL.ne'] at hh
      dsimp only [K]; rw [add_mul,one_mul]
      linarith only [h₁,h₂,hh]
    apply (div_le_div_iff₀ hDp hlo).mpr
    calc
      _ ≤ c*(K*D q t) := mul_le_mul_of_nonneg_left hb hc.le
      _ = (c*K)*D q t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcK hDp.le
  refine ⟨c,hc,?_⟩
  intro q _ χ s hχs hs hz
  by_cases ht : T≤|s.im|
  · have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
    have hDp := (Real.log_pos (by linarith : (1:ℝ)<2*q)).trans_le (hden (NeZero.pos q) (abs_nonneg s.im))
    have hw := div_le_div_of_nonneg_right (min_le_left d (a/K)) hDp.le
    exact False.elim (high χ s ht (by linarith only [hs,hw]) hz)
  · have hw := hlow (q:=q) (abs_nonneg s.im) (le_of_not_ge ht)
    obtain ⟨hr,hn,hi,hl,hm,HU⟩ := low χ s hχs (by linarith only [hs,hw]) hz
    refine ⟨hr,hn,hi,hl,hm,fun β hβ hzβ => HU β ?_ hzβ⟩
    have h0 := hlow (q:=q) (t:=0) le_rfl hT
    rw [zero_add,mul_comm (q:ℝ)] at h0
    linarith only [hβ,h0]

/-- General primitive-growth zero-free theorem. The denominator is
φ(q,2|t|+1)/θ(q,2|t|+1)+log(2q); all characters are covered, and the
possible real exceptional zero is unique for its character and simple. -/
theorem zero_free_region_of_primitive_strip_growth {φ θ : ℕ → ℝ → ℝ} (H : PrimitiveStripGrowth φ θ) :
    ∃ c : ℝ, 0<c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ≠1 ∨ s≠1) → 1-c/stripGrowthDenom φ θ q |s.im|≤s.re → χ.LFunction s=0 →
        IsReal χ ∧ χ≠1 ∧ s.im=0 ∧ s.re<1 ∧ analyticOrderNatAt χ.LFunction s=1 ∧
          ∀ β : ℝ, 1-c/stripGrowthDenom φ θ q 0≤β → χ.LFunction (β:ℂ)=0 → β=s.re := by
  obtain ⟨T,hT,high⟩ := high_zero_free_of_primitive_strip_growth H
  exact zero_free_region_of_high_ordinate_bound _ (by norm_num : (0:ℝ)<1/64000)
    (by linarith) (fun hq ht => log_two_level_le_stripGrowthDenom H hq ht) high

end AnalyticNumberTheory.DirichletLFunctions
