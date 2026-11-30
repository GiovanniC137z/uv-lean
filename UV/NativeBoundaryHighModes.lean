import UV.NativeBoundarySourceVariation
import UV.NativeBoundaryFrequencyMoment

/-! Resolved source frequencies with a normalized positive boundary law.
First variations sum uniformly, while every octave contributes the same
positive quadratic contact. The frequency labels are a comparison choice. -/
noncomputable section
namespace UV.PhysicalBoundary
open MeasureTheory MeasureTheory.Measure Real Finset Set Filter UV.SectorPlane
open scoped Topology ENNReal InnerProductSpace

def octaveMass (n : ℕ) : ℝ := (3/4)*(1/4)^n
def octaveRate (n : ℕ) : ℝ := 2^n
def octaveExcess (n : ℕ) (t : ℝ) : ℝ := octaveMass n*(1-cos (octaveRate n*t))/8

theorem octave_total_mass : HasSum octaveMass 1 := by
  have g := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)).mul_left (3/4:ℝ)
  convert g using 1; norm_num

theorem octave_first_mass (n : ℕ) : octaveMass n*octaveRate n=(3/4)*(1/2:ℝ)^n := by
  rw [octaveMass,octaveRate,mul_assoc,←mul_pow]; norm_num

theorem octave_second_mass (n : ℕ) : octaveMass n*(octaveRate n)^2=3/4 := by
  rw [octaveMass,octaveRate,←pow_mul,Nat.mul_comm,pow_mul,mul_assoc,←mul_pow]
  norm_num

theorem octave_mass_nonneg (n : ℕ) : 0≤octaveMass n := by unfold octaveMass; positivity
theorem excess_summable (t : ℝ) : Summable (fun n => octaveExcess n t) :=
  mode_excess_summable octave_total_mass.summable octave_mass_nonneg octaveRate t

/-- The same two positive boundary laws at field argument 2^n t, mixed
with their original geometric weights. -/
def selectedBoundaryLaw (moving : ℕ → Bool) (t : ℝ) : Measure Bool :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (octaveMass n) • boundaryLaw (moving n) (octaveRate n*t)

theorem selected_boundary_probability (moving : ℕ → Bool) (t : ℝ) : IsProbabilityMeasure (selectedBoundaryLaw moving t) := by
  constructor
  have mass (n : ℕ) : boundaryLaw (moving n) (octaveRate n*t) univ=1 :=
    (boundary_probability _ _).measure_univ
  rw [selectedBoundaryLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,mass,mul_one]
  rw [←ENNReal.ofReal_tsum_of_nonneg octave_mass_nonneg octave_total_mass.summable,octave_total_mass.tsum_eq,ENNReal.ofReal_one]

theorem selected_boundary_mean (moving : ℕ → Bool) (t : ℝ) :
    (∫ b,boundaryCurrent b ∂selectedBoundaryLaw moving t)=∑' n,octaveMass n*upperWeight (moving n) (octaveRate n*t) := by
  letI := selected_boundary_probability moving t
  have hi : Integrable boundaryCurrent (selectedBoundaryLaw moving t) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun b => by
      cases b <;> simp [boundaryCurrent])
  rw [selectedBoundaryLaw,integral_sum_measure hi]
  simp_rw [integral_smul_measure,boundary_mean,ENNReal.toReal_ofReal (octave_mass_nonneg _),smul_eq_mul]

def octaveBoundaryLaw (moving : Bool) := selectedBoundaryLaw (fun _ => moving)

theorem octave_probability (moving : Bool) (t : ℝ) : IsProbabilityMeasure (octaveBoundaryLaw moving t) :=
  selected_boundary_probability _ _

theorem octave_same_band (s : ℝ) (moving : Bool) (t : ℝ) :
    (octaveBoundaryLaw moving t).map (fun _ : Bool => s)=Measure.dirac s := by
  letI := octave_probability moving t
  rw [Measure.map_const,measure_univ,one_smul]

theorem octave_zero_law : octaveBoundaryLaw true 0=octaveBoundaryLaw false 0 := by
  simp [octaveBoundaryLaw,selectedBoundaryLaw,boundaryLaw,upperWeight]

def octaveSignal (moving : Bool) (t : ℝ) := ∫ b,boundaryCurrent b ∂octaveBoundaryLaw moving t

theorem octave_signal_value (moving : Bool) (t : ℝ) :
    octaveSignal moving t=if moving then 1/2+∑' n,octaveExcess n t else 1/2 := by
  rw [octaveSignal,octaveBoundaryLaw,selected_boundary_mean]
  have base := octave_total_mass.mul_right (1/2:ℝ)
  cases moving
  · simpa [upperWeight] using base.tsum_eq
  · have value (n) : octaveMass n*upperWeight true (octaveRate n*t)=octaveMass n*(1/2)+octaveExcess n t := by
      simp [upperWeight,octaveExcess]; ring
    simp_rw [value]
    rw [base.summable.tsum_add (excess_summable t),base.tsum_eq]
    norm_num

theorem octave_excess_bounds (n : ℕ) (t : ℝ) : 0≤octaveExcess n t ∧ octaveExcess n t≤octaveMass n/4 := by
  have h := mul_le_mul_of_nonneg_left (show 1-cos (octaveRate n*t)≤2 by linarith only [neg_one_le_cos (octaveRate n*t)]) (octave_mass_nonneg n)
  exact ⟨div_nonneg (mul_nonneg (octave_mass_nonneg n) (sub_nonneg.mpr (cos_le_one _))) (by norm_num),
    by unfold octaveExcess; linarith⟩

theorem octave_signal_range (moving : Bool) (t : ℝ) : 1/2≤octaveSignal moving t ∧ octaveSignal moving t≤3/4 := by
  rw [octave_signal_value]
  cases moving
  · norm_num
  · simp only [if_true]
    have nonneg (n) := (octave_excess_bounds n t).1
    have bd (n) : octaveExcess n t≤octaveMass n*(1/4) := by
      simpa only [div_eq_mul_inv,one_mul] using (octave_excess_bounds n t).2
    have h := (excess_summable t).tsum_le_tsum bd (octave_total_mass.summable.mul_right (1/4))
    rw [(octave_total_mass.mul_right (1/4)).tsum_eq] at h
    exact ⟨le_add_of_nonneg_right (tsum_nonneg nonneg),by linarith⟩

theorem octave_signal_derivative_zero : HasDerivAt (octaveSignal true) 0 0 := by
  let d := fun n t => octaveMass n*octaveRate n*sin (octaveRate n*t)/8
  let b := fun n : ℕ => (3/4:ℝ)*(1/2:ℝ)^n/8
  have der (n : ℕ) (t : ℝ) : HasDerivAt (octaveExcess n) (d n t) t := by
    have hc := (hasDerivAt_cos (octaveRate n*t)).comp t ((hasDerivAt_id t).const_mul (octaveRate n))
    convert ((((hasDerivAt_const t (1:ℝ)).sub hc).const_mul (octaveMass n)).div_const 8) using 1
    dsimp [d]; ring
  have bd (n : ℕ) (t : ℝ) : ‖d n t‖≤b n := by
    dsimp only [d,b]
    rw [octave_first_mass,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤3/4*(1/2:ℝ)^n)]
    rw [abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)) (by norm_num)
  have sum : Summable b := ((hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).summable.mul_left (3/4:ℝ)).div_const 8
  have hd := hasDerivAt_tsum sum der bd (excess_summable 0) 0
  have eq : octaveSignal true=fun t => (1/2:ℝ)+∑' n,octaveExcess n t := funext fun t => by simp [octave_signal_value]
  rw [eq]
  simpa [d] using hd.const_add (1/2:ℝ)

end UV.PhysicalBoundary
