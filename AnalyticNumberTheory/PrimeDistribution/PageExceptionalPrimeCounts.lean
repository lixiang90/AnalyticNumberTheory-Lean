import AnalyticNumberTheory.PrimeDistribution.PageProgressionMainEstimate
import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionDensity
import AnalyticNumberTheory.PrimeDistribution.ProgressionLogWeightRemoval

/-! # The Page-family exceptional prime number theorem in reduced residue classes -/

noncomputable section

open Set

namespace AnalyticNumberTheory.PrimeDistribution

/-- The same optional simple real zero gives the ψ, θ and ordinary prime
counting main terms throughout a Page family. In the π formula the correction
is χ(a)/φ(q) times the integral of t^(β−1)/log t from two to y. -/
theorem page_exceptional_prime_counts :
    ∃ κ c C : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 < c ∧ c ≤ κ/2 ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x → ∃ e : Σ m : ℕ, DirichletCharacter ℂ m, ∀ {q : ℕ} [NeZero q],
      (q : ℝ) ≤ Real.exp (κ*Real.sqrt (Real.log x)) → ∃ Z : Option (ProgressionExceptionalZero q),
        (∀ z : ProgressionExceptionalZero q, Z = some z →
          (⟨z.character.conductor,z.character.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = e) ∧
        ∀ {a : ℕ}, a.Coprime q →
          let R := C*x*Real.exp (-c*Real.sqrt (Real.log x))
          (∀ {y : ℝ}, 1 ≤ y → y ≤ x → |psiAP y q a-progressionPowerMain Z a y| ≤ R ∧
            |thetaAP y q a-progressionPowerMain Z a y| ≤ R) ∧
          (∀ {y : ℝ}, 2 ≤ y → y ≤ x → |piAP y q a-
            (logIntegral y-progressionExceptionalPrimeIntegral Z a y)/(q.totient : ℝ)| ≤ R) := by
  obtain ⟨κ,c,A,hκ,hκ',hc,hc',hA,HP⟩ := page_psiAP_thetaAP_exceptional
  let C := max A ((A+6)/Real.log 2)
  have hlog := Real.log_pos one_lt_two
  refine ⟨κ,c,C,hκ,hκ',hc,hc',hA.trans_le (le_max_left ..),?_⟩
  intro x hx
  obtain ⟨e,He⟩ := HP hx
  refine ⟨e,?_⟩
  intro q _ hq
  obtain ⟨Z,hpair,H⟩ := He hq
  refine ⟨Z,hpair,?_⟩
  intro a ha R
  let E := x*Real.exp (-c*Real.sqrt (Real.log x))
  have hE : 1 ≤ E := one_le_page_error_scale (by linarith) hx
  have he := mul_le_mul_of_nonneg_right (show A ≤ C from le_max_left ..) (zero_le_one.trans hE)
  have hR : R = C*E := mul_assoc ..
  rw [hR]
  constructor
  · intro y hy hyx
    obtain ⟨hψ,hθ⟩ := H ha hy hyx
    exact ⟨hψ.trans ((mul_assoc ..).le.trans he),hθ.trans ((mul_assoc ..).le.trans he)⟩
  · intro y hy hyx
    let m : ℝ := q.totient
    let I := (logIntegral y-progressionExceptionalPrimeIntegral Z a y)/m
    let v := progressionPowerMain Z a 2/Real.log 2
    have hθ (t : ℝ) (ht : t ∈ Icc 2 y) : |thetaAP t q a-progressionPowerMain Z a t| ≤ A*E :=
      (H ha (one_le_two.trans ht.1) (ht.2.trans hyx)).2.trans_eq (mul_assoc ..)
    have hs : Icc (2 : ℝ) y ⊆ Ioi 0 := fun _ ht => zero_lt_two.trans_le ht.1
    have hg : ContinuousOn (fun t : ℝ => (1-progressionExceptionalDensity Z a t)/m) (Icc 2 y) :=
      (continuousOn_const.sub ((continuousOn_progressionExceptionalDensity Z a).mono hs)).div_const m
    have hpi := abs_piAP_sub_density_integral_le hy q a
      (fun t ht => hasDerivAt_progressionPowerMain Z a (zero_lt_two.trans_le ht.1)) hg hθ
    rw [integral_progression_density_div_log Z a hy] at hpi
    change |piAP y q a-(v+I)| ≤ A*E/Real.log 2 at hpi
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
    have h₂ := (abs_progressionPowerMain_le Z a (y:=2) one_le_two).trans
      (div_le_self (by norm_num) hφ)
    have hv : |v| ≤ 6/Real.log 2 := by
      dsimp [v]
      rw [abs_div,abs_of_pos hlog]
      exact div_le_div_of_nonneg_right (by linarith only [h₂]) hlog.le
    calc
      _ = |(piAP y q a-(v+I))+v| := by dsimp [I,m]; congr 1; ring
      _ ≤ A*E/Real.log 2+6/Real.log 2 := (abs_add_le _ _).trans (add_le_add hpi hv)
      _ ≤ A*E/Real.log 2+6*E/Real.log 2 := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hE]) hlog.le)
      _ = ((A+6)/Real.log 2)*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hE)

end AnalyticNumberTheory.PrimeDistribution
