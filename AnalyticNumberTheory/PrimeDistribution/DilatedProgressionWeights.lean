import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

/-! # Dilated prime progressions and weights supported at a single dilation -/

noncomputable section
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt
namespace AnalyticNumberTheory.PrimeDistribution

/-- Von Mangoldt mass of positive n with an ≤ y and an in class l modulo q,
for a positive dilation a. -/
def dilatedPsi (y : ℝ) (a q l : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y/a⌋₊ with a*n ≡ l [MOD q], Λ n

/-- If ar represents l and a is invertible modulo q, dilation changes
the cutoff to y/a and the residue to r. -/
theorem dilatedPsi_eq_psiAP (y : ℝ) {a q l r : ℕ} (ha : a.Coprime q)
    (hr : a*r ≡ l [MOD q]) : dilatedPsi y a q l = psiAP (y/a) q r := by
  unfold dilatedPsi psiAP
  apply sum_congr (filter_congr fun n _ => ?_) (fun _ _ => rfl)
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime ha.symm (h.trans hr.symm),
    fun h => (h.mul_left a).trans hr⟩

/-- The dilated progression error centered at the full Chebyshev mass at
the dilated endpoint divided by the totient. -/
def dilatedPsiError (y : ℝ) (a q l : ℕ) : ℝ :=
  dilatedPsi y a q l-Chebyshev.psi (y/a)/q.totient

/-- Absolute value of a weighted sum of dilated errors over all positive
dilations up to T that are coprime to the modulus. -/
def weightedDilatedPsiError (g : ℕ → ℝ) (T : ℕ) (y : ℝ) (q l : ℕ) : ℝ :=
  |∑ a ∈ Icc 1 T with a.Coprime q, g a*dilatedPsiError y a q l|

/-- Weight of mass a supported at the single dilation a. -/
def singleDilationWeight (a n : ℕ) : ℝ := if n=a then a else 0

/-- The dilation weight is nonnegative at every argument. -/
theorem singleDilationWeight_nonneg (a n : ℕ) : 0 ≤ singleDilationWeight a n := by
  unfold singleDilationWeight
  split <;> positivity

/-- Every prefix has mass at most its endpoint, uniformly in the
choice of the support of the weight. -/
theorem singleDilationWeight_prefix (a : ℕ) {u : ℝ} (hu : 0≤u) :
    (∑ n ∈ Icc 1 ⌊u⌋₊, singleDilationWeight a n) ≤ u := by
  by_cases h : a ∈ Icc 1 ⌊u⌋₊
  · simpa [singleDilationWeight,h] using (Nat.le_floor_iff hu).mp (mem_Icc.mp h).2
  · simp [singleDilationWeight,h,hu]

/-- The prefix bound in particular permits every nonnegative logarithmic
power, with constant one independent of the dilation. -/
theorem singleDilationWeight_prefix_log (a : ℕ) {u r : ℝ} (hu : exp 1 ≤ u) (hr : 0 ≤ r) :
    (∑ n ∈ Icc 1 ⌊u⌋₊, singleDilationWeight a n) ≤ u*(log u)^r := by
  have hu₀ := (exp_pos 1).trans_le hu
  exact (singleDilationWeight_prefix a hu₀.le).trans
    (le_mul_of_one_le_right hu₀.le (one_le_rpow ((le_log_iff_exp_le hu₀).mpr hu) hr))

/-- At endpoint twice the supported dilation, the class of twice the
dilation contains the full von Mangoldt mass log 2. -/
theorem weightedDilatedPsiError_single_double {a q T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T)
    (hc : a.Coprime q) (hq : 3 ≤ q) :
    (a : ℝ)*log 2/2 ≤ weightedDilatedPsiError (singleDilationWeight a) T (2*(a : ℝ)) q (a*2) := by
  have ha₀ : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hend : 2*(a : ℝ)/a=2 := by field_simp
  have hI : Icc 1 (2 : ℕ)={1,2} := by decide
  have hJ : Icc 0 (2 : ℕ)={0,1,2} := by decide
  have htwo : Λ 2=log 2 := by simpa only [Nat.cast_ofNat] using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hψ : Chebyshev.psi 2=log 2 := by
    rw [Chebyshev.psi_eq_sum_Icc,show ⌊(2 : ℝ)⌋₊=2 by norm_num,hJ]
    simp [htwo]
  have hd : dilatedPsi (2*(a : ℝ)) a q (a*2)=log 2 := by
    rw [dilatedPsi,hend,show ⌊(2 : ℝ)⌋₊=2 by norm_num,hI,sum_filter]
    simp [htwo,Nat.ModEq.refl]
  have hmem : a ∈ (Icc 1 T).filter (fun n => n.Coprime q) := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,haT⟩,hc⟩
  have hφ : (2 : ℝ) ≤ q.totient := by
    have hp := Nat.totient_pos.mpr (show 0<q by omega)
    have hn := @Nat.totient_eq_one_iff q
    exact_mod_cast (show 2 ≤ q.totient by omega)
  have hv := div_le_div_of_nonneg_left (log_pos one_lt_two).le (by norm_num : (0:ℝ)<2) hφ
  have he : log 2/2 ≤ dilatedPsiError (2*(a:ℝ)) a q (a*2) := by
    rw [dilatedPsiError,hd,hend,hψ];linarith only [hv]
  have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg a)
  unfold weightedDilatedPsiError
  simp only [singleDilationWeight,ite_mul,zero_mul,sum_ite_eq',hmem,ite_true]
  rw [mul_div_assoc]
  exact hm.trans (le_abs_self _)

end AnalyticNumberTheory.PrimeDistribution
