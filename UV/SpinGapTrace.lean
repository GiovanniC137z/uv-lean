import UV.SpinGapPauli
import UV.SpinGapWeighted
import UV.ContinueCollarAngular

/-! Joint proper-time trace in the angular and chirality decomposition.
The scalar row estimate initially costs t⁻⁴. One half of its stretched
exponential absorbs the excess powers after the angular sum. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.ContinueCollarHSIdentity (weightedCollarMultiplier weighted_collar_multiplier_norm_sq collarHSSq)
open UV.FurtherBoundaryCollar (stretched_exponential_absorbs_power stretched_exponential_integrableOn)
open scoped ENNReal

abbrev ModeOperator := ComplexRadialL2 →L[ℂ] ComplexRadialL2

def radialBound (M L k t : ℝ) := exp (2*M) * (L/t^4 * exp (-k*t^(-3/5:ℝ)))

def angularFactor (t ν : ℝ) := exp (-(1/4*t)*ν^2)

theorem weighted_pauli_mode {ι : Type*} {c M L k t ν β : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : t ∈ Ioc (0:ℝ) 1)
    {s : Fin 2} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*c) r ≤ shiftedPotential ν β (M-ν^2/8) s r)
    {H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2} (hH : PauliHeat ν β (M-ν^2/8) s H)
    (F : ℝ → ℝ) (hF : AEStronglyMeasurable F radialMeasure)
    (hF0 : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hdiag : ∀ r ∈ Ioc (0:ℝ) 1, F r * exp (-r^2/t) * spectralHeatDiagonal c b e (2*t) r ≤
      (L/t^4) * exp (-k * t ^ (-3/5 : ℝ))) :
    ∃ A : ModeOperator, (∀ x, ∀ᵐ r ∂radialMeasure,
      A x r = weightedCollarMultiplier F t r * complexify (H t) x r) ∧
      collarHSSq (complexRadialBasis b) A ≤
        ENNReal.ofReal (radialBound M L k t * angularFactor t ν) := by
  let m := M-ν^2/8
  let D := fun r => exp (m*t)^2 * spectralHeatDiagonal c b e (2*t) r
  have hD : ∀ r, 0 ≤ D r := fun r =>
    mul_nonneg (sq_nonneg _) (spectralHeatDiagonal_nonneg _ _ _ _ r)
  have hvec (f : RealRadialL2) : ∀ᵐ r ∂radialMeasure, (H t f r)^2 ≤ D r * ‖f‖^2 := by
    have hb := heat_vector_bound hc b e he ht.1 (shiftedPotential_smooth _ _ _ _) hm
      (pauliHeat_shift hH) f
    filter_upwards [hb,Lp.coeFn_smul (exp (-(m*t))) (H t f)] with r hv hs
    change ((exp (-(m*t)) • H t f : RealRadialL2) r)^2 ≤ _ at hv
    rw [hs,Pi.smul_apply,smul_eq_mul,mul_pow,exp_neg,inv_pow,inv_mul_le_iff₀ (by positivity)] at hv
    exact hv.trans_eq (mul_assoc _ _ _).symm
  have hM' : AEStronglyMeasurable (weightedCollarMultiplier F t) radialMeasure := by
    unfold weightedCollarMultiplier
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hF).mul
        (by fun_prop : Continuous (fun r : ℝ => Real.exp (-r^2/(2*t)))).aestronglyMeasurable)
  have hK : ∀ᵐ r ∂radialMeasure, ‖weightedCollarMultiplier F t r‖^2 * D r ≤
      radialBound M L k t * angularFactor t ν := by
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr
    rw [weighted_collar_multiplier_norm_sq (hF0 r hr)]
    have hExp : exp (m*t)^2 ≤ exp (2*M) * angularFactor t ν := by
      rw [sq,←exp_add,angularFactor,←exp_add,exp_le_exp]
      unfold m
      linarith [mul_le_mul_of_nonneg_left ht.2 hM]
    have ht0 := ht.1
    calc
      _ = exp (m*t)^2 * (F r * exp (-r^2/t) * spectralHeatDiagonal c b e (2*t) r) := by
        unfold D; ring
      _ ≤ exp (m*t)^2 * (L/t^4 * exp (-k * t ^ (-3/5 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hdiag _ hr) (sq_nonneg _)
      _ ≤ (exp (2*M) * angularFactor t ν) * (L/t^4 * exp (-k * t ^ (-3/5 : ℝ))) :=
        mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = _ := by unfold radialBound; ring
  letI := actual_green_index_countable hc b e he
  obtain ⟨A,hA,_,ha⟩ := weighted_columns b (H t) D hD hvec _ hM' hK
  exact ⟨A,hA,ha⟩

def jointTrace {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2)
    (A : ℤ → Fin 2 → ModeOperator) : ℝ≥0∞ :=
  ∑' n : ℤ, ∑ s : Fin 2, collarHSSq (complexRadialBasis b) (A n s)

def angularConstant : ℝ := 2 + sqrt (π/(1/4))

theorem angular_trace_bound {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2)
    (A : ℤ → Fin 2 → ModeOperator) {D t θ : ℝ} (hD : 0 ≤ D) (ht : t ∈ Ioc (0:ℝ) 1)
    (hb : ∀ n s, collarHSSq (complexRadialBasis b) (A n s) ≤
      ENNReal.ofReal (D * angularFactor t (n+θ))) :
    jointTrace b A ≤ ENNReal.ofReal (2*D*(angularConstant*t^(-1/2:ℝ))) := by
  obtain ⟨hs,hg⟩ := UV.ContinueCollarAngular.shifted_angular_short_time_bound
    (a := 1/4) (by norm_num) ht.1 ht.2 θ
  let G := fun n : ℤ => angularFactor t (n+θ)
  have hG (n) : 0 ≤ G n := (exp_pos _).le
  calc
    _ ≤ ∑' n, ENNReal.ofReal (2*D * G n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [Fin.sum_univ_two,show 2*D * G n = D*G n + D*G n by ring,
        ENNReal.ofReal_add (mul_nonneg hD (hG _)) (mul_nonneg hD (hG _))]
      exact add_le_add (hb n 0) (hb n 1)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (hG n))
        (hs.mul_left (2*D)),tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg (by positivity))

theorem trace_envelope {M L k : ℝ} (hL : 0 ≤ L) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      2*radialBound M L k t*(angularConstant*t^(-1/2:ℝ)) ≤
      C/t * exp (-(k/2)*t^(-3/5:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := stretched_exponential_absorbs_power (T:=1) (a:=3/5)
    (by norm_num) (show 0 < k/2 by positivity) (7/2)
  let a := 2*exp (2*M)*L*angularConstant
  have ha : 0 ≤ a := by unfold a angularConstant; positivity
  refine ⟨a*B+1,by positivity,?_⟩
  intro t ht
  have ht0 := ht.1
  have hid : t^(-(7/2):ℝ) = t^(-1/2:ℝ) / t^3 := by
    rw [show (-(7/2):ℝ) = -1/2 - ((3:ℕ):ℝ) by norm_num,rpow_sub ht0,rpow_natCast]
  have hbb : t^(-1/2:ℝ)/t^3 * exp (-(k/2)*t^(-3/5:ℝ)) ≤ B := by
    rw [←hid]
    simpa only [show (-(3/5):ℝ) = -3/5 by norm_num] using hb t ht
  have he : exp (-k*t^(-3/5:ℝ)) = exp (-(k/2)*t^(-3/5:ℝ))^2 := by
    rw [sq,←exp_add]; congr 1;ring
  calc
    _ = (a * (t^(-1/2:ℝ)/t^3 * exp (-(k/2)*t^(-3/5:ℝ)))) / t *
        exp (-(k/2)*t^(-3/5:ℝ)) := by
      unfold radialBound a
      rw [he]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hbb ha).trans (by linarith)) ht0.le

end UV.SpinGap
