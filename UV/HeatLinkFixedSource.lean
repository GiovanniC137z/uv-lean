import UV.HeatLinkOrdinaryProduct
import UV.HeatLinkProbedVacuum

/-! Positive normalization and fixed-width coefficients with the Maxwell
law, inverse minors and vacuum evaluated on a single random field. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.HeatLinkProbe UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
namespace UV.HeatLinkMaxwell

theorem fixed_field_measurable (s : ℝ) {a : ℝ} (ha : 0<a) :
    Measurable (fun p : Sample × OSFourSpace => field s a p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp
  exact measurable_pi_lambda _ fun i => (measurable_const (a := s)).mul
    (component_parameter measurable_const (fun _ => ha) measurable_fst measurable_snd (osAxis i))

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {a m : ℝ} (ha : 0<a) (hm : 0<m) (s e : ℝ)

def fixedWeight (m : ℝ) (X : Sample) : ℝ :=
  chiralVacuum (fun i => hopping false periodBasis ha e m (field_smooth s ha X).continuous (d i))

include hm in
theorem fixed_bounds (X : Sample) :
    1 ≤ fixedWeight d ha s e m X ∧
    fixedWeight d ha s e m X ≤ exp ((periodSquare periodBasis a).toReal/(2*m^2)) :=
  fixed_vacuum_bounds ha hm e (field_smooth s ha X).continuous (field_periodic s a X) d

theorem fixed_measurable (m : ℝ) : Measurable (fixedWeight d ha s e m) := by
  haveI := chiral_index_countable d
  exact vacuum_parameter (A:=field s a) periodBasis measurable_const (fun _ => ha)
    measurable_const m (fixed_field_measurable s ha) (fun X => (field_smooth s ha X).continuous) d

def fixedPartition (m : ℝ) := ∫ X, fixedWeight d ha s e m X ∂commonGaussian 4

include hm in
theorem fixed_partition :
    Integrable (fixedWeight d ha s e m) (commonGaussian 4) ∧
    1 ≤ fixedPartition d ha s e m ∧
    fixedPartition d ha s e m ≤ exp ((periodSquare periodBasis a).toReal/(2*m^2)) := by
  let C := exp ((periodSquare periodBasis a).toReal/(2*m^2))
  have hi : Integrable (fixedWeight d ha s e m) (commonGaussian 4) := by
    apply (integrable_const C).mono' (fixed_measurable d ha s e m).aestronglyMeasurable
    filter_upwards with X
    have h := fixed_bounds d ha hm s e X
    rw [Real.norm_of_nonneg (zero_le_one.trans h.1)]
    exact h.2
  refine ⟨hi,?_,?_⟩
  · simpa [fixedPartition] using integral_mono (integrable_const (1:ℝ)) hi
      (fun X => (fixed_bounds d ha hm s e X).1)
  · simpa [fixedPartition,C] using integral_mono hi (integrable_const C)
      (fun X => (fixed_bounds d ha hm s e X).2)

include hm in
theorem fixed_partition_continuous : Continuous (fun t => fixedPartition d ha s t m) := by
  apply continuous_of_dominated (F:=fun t X => fixedWeight d ha s t m X)
    (bound:=fun _ => exp ((periodSquare periodBasis a).toReal/(2*m^2)))
  · exact fun t => (fixed_measurable d ha s t m).aestronglyMeasurable
  · intro t
    filter_upwards with X
    have h := fixed_bounds d ha hm s t X
    rw [Real.norm_of_nonneg (zero_le_one.trans h.1)]
    exact h.2
  · exact integrable_const _
  · exact ae_of_all _ fun X => fixed_vacuum_continuous periodBasis ha m
      (field_smooth s ha X).continuous d

variable {n : ℕ} (v w : Fin n → SpinSpace periodBasis)
def fixedMinor (X : Sample) :=
  (fixedWeight d ha s e m X : ℂ) *
    openMinor ha hm e (field_smooth s ha X).continuous (field_periodic s a X) v w

theorem fixed_minor_integrable {J : Sample → ℂ} (hJ : Integrable J (commonGaussian 4)) :
    Integrable (fun X => fixedMinor d ha hm s e v w X * J X) (commonGaussian 4) := by
  have hM := open_minor_parameter (A:=field s a) periodBasis measurable_const (fun _ => ha)
    (measurable_const (a:=e)) hm (fixed_field_measurable s ha)
    (fun X => (field_smooth s ha X).continuous) (field_periodic s a) v w
  let L := ∏ i, (‖v i‖*(m⁻¹*‖w i‖))
  let B := exp ((periodSquare periodBasis a).toReal/(2*m^2))
  apply (hJ.norm.const_mul (B*L)).mono'
    (((Complex.continuous_ofReal.measurable.comp (fixed_measurable d ha s e m)).mul hM).aestronglyMeasurable.mul
      hJ.aestronglyMeasurable)
  filter_upwards with X
  have h := fixed_bounds d ha hm s e X
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h.1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h.2
    (open_minor_bound ha hm e (field_smooth s ha X).continuous (field_periodic s a X) v w)
    (norm_nonneg _) (exp_pos _).le) (norm_nonneg _)

end UV.HeatLinkMaxwell
