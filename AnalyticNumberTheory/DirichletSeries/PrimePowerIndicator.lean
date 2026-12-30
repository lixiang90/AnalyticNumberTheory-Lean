import AnalyticNumberTheory.DirichletSeries.PrimeAbscissa

/-! # Completely multiplicative coefficients supported on powers of one prime -/

noncomputable section
open Complex Nat
open scoped Classical ArithmeticFunction.Moebius
namespace AnalyticNumberTheory.DirichletSeries

/-- Indicator of the powers of a fixed base, including the zeroth power. -/
def primePowerIndicator (p n : ℕ) : ℂ := if ∃ k : ℕ, n = p^k then 1 else 0

variable {p : ℕ} {s : ℂ}

/-- The indicator is one at every power, including one itself. -/
theorem primePowerIndicator_pow (p k : ℕ) : primePowerIndicator p (p^k) = 1 :=
  ite_eq_left ⟨k,rfl⟩

/-- A product is a power of p exactly when both factors are powers of p. -/
theorem mul_eq_prime_pow_iff (hp : p.Prime) (m n : ℕ) :
    (∃ k : ℕ, m*n = p^k) ↔ (∃ i : ℕ, m = p^i) ∧ (∃ j : ℕ, n = p^j) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show m ∣ p^k by rw [← hk]; exact dvd_mul_right _ _)
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (show n ∣ p^k by rw [← hk]; exact dvd_mul_left _ _)
    exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    exact ⟨i+j,(pow_add _ _ _).symm⟩

/-- The powers of one prime, with coefficient one, define a completely multiplicative sequence. -/
theorem isCompletelyMultiplicative_primePowerIndicator (hp : p.Prime) :
    IsCompletelyMultiplicative (primePowerIndicator p) := by
  refine ⟨?_,by simpa using primePowerIndicator_pow p 0,fun m n => ?_⟩
  · simp [primePowerIndicator,Ne.symm (pow_ne_zero _ hp.ne_zero)]
  · simp only [primePowerIndicator,mul_eq_prime_pow_iff hp]
    split_ifs <;> simp_all

/-- Away from one and p, the Möbius twist of this indicator vanishes. -/
theorem moebiusTwist_primePowerIndicator_eq_zero (hp : p.Prime) {n : ℕ}
    (hn : n ∉ ({1,p} : Finset ℕ)) : moebiusTwist (primePowerIndicator p) n = 0 := by
  rw [moebiusTwist,primePowerIndicator]
  split
  · next h =>
      obtain ⟨k,rfl⟩ := h
      have hk : k ≠ 0 := by rintro rfl; simp at hn
      have hk' : k ≠ 1 := by rintro rfl; simp at hn
      simp [ArithmeticFunction.moebius_apply_prime_pow hp hk,hk']
  · simp

private theorem twisted_indicator_term_eq_zero (hp : p.Prime) (s : ℂ) (n : ℕ)
    (hn : n ∉ ({1,p} : Finset ℕ)) :
    LSeries.term (moebiusTwist (primePowerIndicator p)) s n = 0 := by
  simp [LSeries.term_def,moebiusTwist_primePowerIndicator_eq_zero hp hn]

/-- The twist is a Dirichlet polynomial and is absolutely convergent throughout the plane. -/
theorem summable_moebiusTwist_primePowerIndicator (hp : p.Prime) (s : ℂ) :
    LSeriesSummable (moebiusTwist (primePowerIndicator p)) s :=
  summable_of_ne_finset_zero (twisted_indicator_term_eq_zero hp s)

/-- Its two terms give exactly the denominator of the geometric Euler factor. -/
theorem LSeries_moebiusTwist_primePowerIndicator (hp : p.Prime) (s : ℂ) :
    LSeries (moebiusTwist (primePowerIndicator p)) s = 1 - (p:ℂ)^(-s) := by
  have he : primePowerIndicator p p = 1 := by simpa using primePowerIndicator_pow p 1
  rw [LSeries,tsum_eq_sum (twisted_indicator_term_eq_zero hp s)]
  simp [Finset.sum_pair hp.ne_one.symm,LSeries.term_def,hp.ne_zero,moebiusTwist,
    ArithmeticFunction.moebius_apply_prime hp,he,
    (isCompletelyMultiplicative_primePowerIndicator hp).2.1,cpow_neg,sub_eq_add_neg,neg_div]

/-- The indicator has a nontrivial geometric factor with threshold zero. -/
theorem primePowerAbscissa_primePowerIndicator (hp : p.Prime) :
    primePowerAbscissa (primePowerIndicator p) = 0 := by
  have he : primePowerIndicator p p = 1 := by simpa using primePowerIndicator_pow p 1
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · simp only [primePowerIndicator]
    split <;> simp
  · simpa [he] using le_primePowerAbscissa (f := primePowerIndicator p) hp (by simp [he])

/-- The finite twist has absolute abscissa negative infinity. -/
theorem abscissaOfAbsConv_moebiusTwist_primePowerIndicator (hp : p.Prime) :
    LSeries.abscissaOfAbsConv (moebiusTwist (primePowerIndicator p)) = ⊥ :=
  le_bot_iff.mp (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun σ _ =>
    summable_moebiusTwist_primePowerIndicator hp σ)

/-- The absolute abscissa of the original series is zero. -/
theorem abscissaOfAbsConv_primePowerIndicator (hp : p.Prime) :
    LSeries.abscissaOfAbsConv (primePowerIndicator p) = 0 := by
  rw [(isCompletelyMultiplicative_primePowerIndicator hp).abscissaOfAbsConv_eq_max,
    abscissaOfAbsConv_moebiusTwist_primePowerIndicator hp,primePowerAbscissa_primePowerIndicator hp,
    max_eq_right bot_le]

/-- Twisting may strictly lower the absolute abscissa even for completely
multiplicative coefficients taking values in zero and one. -/
theorem moebiusTwist_strict_drop (hp : p.Prime) :
    LSeries.abscissaOfAbsConv (moebiusTwist (primePowerIndicator p)) <
      LSeries.abscissaOfAbsConv (primePowerIndicator p) := by
  rw [abscissaOfAbsConv_moebiusTwist_primePowerIndicator hp,
    abscissaOfAbsConv_primePowerIndicator hp]
  exact EReal.bot_lt_zero

/-- Absolute convergence holds exactly on the open right half-plane. -/
theorem summable_primePowerIndicator_iff (hp : p.Prime) :
    LSeriesSummable (primePowerIndicator p) s ↔ 0 < s.re := by
  constructor
  · intro hs
    have he : primePowerIndicator p p = 1 := by simpa using primePowerIndicator_pow p 1
    have h := (isCompletelyMultiplicative_primePowerIndicator hp).norm_term_prime_lt_one hs hp
    rw [norm_term_prime_lt_one_iff hp (by simp [he])] at h
    simpa [he] using h
  · intro hs
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [abscissaOfAbsConv_primePowerIndicator hp,← EReal.coe_zero,EReal.coe_lt_coe_iff]
    exact hs

/-- Summing the original series by inverting its two-term twist. -/
theorem LSeries_primePowerIndicator (hp : p.Prime) (hs : 0 < s.re) :
    LSeries (primePowerIndicator p) s = (1 - (p:ℂ)^(-s))⁻¹ := by
  rw [← LSeries_moebiusTwist_primePowerIndicator hp,
    (isCompletelyMultiplicative_primePowerIndicator hp).LSeries_moebiusTwist
      ((summable_primePowerIndicator_iff hp).mpr hs),inv_inv]

end AnalyticNumberTheory.DirichletSeries
