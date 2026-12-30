import AnalyticNumberTheory.DirichletSeries.Operations
import AnalyticNumberTheory.DirichletSeries.Uniqueness

/-! # Finite products of Dirichlet series and recovery of convolutions -/

noncomputable section
open Complex Filter
open scoped LSeries.notation
namespace AnalyticNumberTheory.DirichletSeries

variable {ι : Type*} {I : Finset ι} {f : ι → ArithmeticFunction ℂ} {s : ℂ}

/-- A finite convolution converges absolutely at every common point of absolute convergence. -/
theorem LSeriesSummable_prod (hf : ∀ i ∈ I, LSeriesSummable ↗(f i) s) :
    LSeriesSummable ↗(∏ i ∈ I, f i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using LSeriesSummable_one s
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    exact ArithmeticFunction.LSeriesSummable_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A product indexed by a finite set is represented by the convolution of the factors.
There is no separate convergence assumption on the convolution. -/
theorem LSeries_prod (hf : ∀ i ∈ I, LSeriesSummable ↗(f i) s) :
    LSeries ↗(∏ i ∈ I, f i) s = ∏ i ∈ I, LSeries ↗(f i) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,ArithmeticFunction.one_eq_delta,
      LSeries_delta,Pi.one_apply]
  | @insert i I hi ih =>
    have hI : ∀ j ∈ I, LSeriesSummable ↗(f j) s := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ArithmeticFunction.LSeries_mul'
      (hf i (Finset.mem_insert_self _ _)) (LSeriesSummable_prod hI),ih hI]

variable {g h : ArithmeticFunction ℂ} {z : ℕ → ℂ}

/-- Equality on the tail of a sequence escaping to the right detects equality
of arithmetic functions, assuming absolute convergence along that tail. -/
theorem arithmeticFunction_eq_iff_on_seq (hz : Tendsto (fun k => (z k).re) atTop atTop)
    (hg : ∀ᶠ k in atTop, LSeriesSummable ↗g (z k))
    (hh : ∀ᶠ k in atTop, LSeriesSummable ↗h (z k)) :
    g = h ↔ ∀ᶠ k in atTop, LSeries ↗g (z k) = LSeries ↗h (z k) := by
  refine ⟨fun e => by rw [e]; exact Eventually.of_forall fun _ => rfl,fun he => ?_⟩
  obtain ⟨k,hg',hh'⟩ := (hg.and hh).exists
  have e := eq_of_LSeries_eq_on_seq
    (hg'.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (hh'.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) hz he
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · exact e n hn

/-- A finite product identity on any sequence tending to the right
characterizes the convolution of the coefficients. -/
theorem LSeries_prod_eq_iff_on_seq (hz : Tendsto (fun k => (z k).re) atTop atTop)
    (hf : ∀ᶠ k in atTop, ∀ i ∈ I, LSeriesSummable ↗(f i) (z k))
    (hh : ∀ᶠ k in atTop, LSeriesSummable ↗h (z k)) :
    (∀ᶠ k in atTop, (∏ i ∈ I, LSeries ↗(f i) (z k)) = LSeries ↗h (z k)) ↔
      (∏ i ∈ I, f i) = h := by
  rw [arithmeticFunction_eq_iff_on_seq hz (hf.mono fun _ hk => LSeriesSummable_prod hk) hh]
  apply eventually_congr
  filter_upwards [hf] with k hk
  rw [LSeries_prod hk]

/-- Two factors can be compared to a proposed product by sampling the
Dirichlet series on a sequence whose real parts tend to infinity. -/
theorem LSeries_mul_eq_iff_on_seq {a b : ArithmeticFunction ℂ}
    (hz : Tendsto (fun k => (z k).re) atTop atTop)
    (ha : ∀ᶠ k in atTop, LSeriesSummable ↗a (z k))
    (hb : ∀ᶠ k in atTop, LSeriesSummable ↗b (z k))
    (hh : ∀ᶠ k in atTop, LSeriesSummable ↗h (z k)) :
    (∀ᶠ k in atTop, LSeries ↗a (z k) * LSeries ↗b (z k) = LSeries ↗h (z k)) ↔ a*b = h := by
  rw [arithmeticFunction_eq_iff_on_seq hz
    ((ha.and hb).mono fun _ hk => ArithmeticFunction.LSeriesSummable_mul hk.1 hk.2) hh]
  apply eventually_congr
  filter_upwards [ha,hb] with k ha' hb'
  rw [ArithmeticFunction.LSeries_mul' ha' hb']

variable {σ : ℝ}

/-- The half-plane identity for a finite product is equivalent to equality of
arithmetic functions. For necessity it suffices to use large positive integers. -/
theorem LSeries_prod_eq_iff
    (hf : ∀ s : ℂ, σ < s.re → ∀ i ∈ I, LSeriesSummable ↗(f i) s)
    (hh : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗h s) :
    (∀ s : ℂ, σ < s.re → (∏ i ∈ I, LSeries ↗(f i) s) = LSeries ↗h s) ↔
      (∏ i ∈ I, f i) = h := by
  constructor
  · intro he
    have hz : Tendsto (fun k : ℕ => (k:ℂ).re) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    have hx := hz.eventually (eventually_gt_atTop σ)
    exact (LSeries_prod_eq_iff_on_seq (z := fun k => (k:ℂ)) hz
      (hx.mono fun k hk => hf _ hk) (hx.mono fun k hk => hh _ hk)).mp
        (hx.mono fun k hk => he _ hk)
  · intro e s hs
    rw [← e,LSeries_prod (hf s hs)]

/-- The product of two absolutely convergent series agrees on a right half-plane
with a third such series exactly when their coefficients convolve to its coefficients. -/
theorem LSeries_mul_eq_iff {a b : ArithmeticFunction ℂ}
    (ha : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗a s)
    (hb : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗b s)
    (hh : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗h s) :
    (∀ s : ℂ, σ < s.re → LSeries ↗a s * LSeries ↗b s = LSeries ↗h s) ↔ a*b = h := by
  constructor
  · intro he
    have hz : Tendsto (fun k : ℕ => (k:ℂ).re) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    have hx := hz.eventually (eventually_gt_atTop σ)
    exact (LSeries_mul_eq_iff_on_seq (z := fun k => (k:ℂ)) hz
      (hx.mono fun k hk => ha _ hk) (hx.mono fun k hk => hb _ hk)
      (hx.mono fun k hk => hh _ hk)).mp (hx.mono fun k hk => he _ hk)
  · intro e s hs
    rw [← e,ArithmeticFunction.LSeries_mul' (ha s hs) (hb s hs)]

end AnalyticNumberTheory.DirichletSeries
