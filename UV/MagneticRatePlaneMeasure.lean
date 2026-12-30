import UV.MagneticRateLandau
import UV.MagneticRatePhysical
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The squared norm of Cartesian momentum in one plane. The Fourier normalization is included in the measure before taking the pushforward. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def square (p : Plane) := ‖p‖ ^ 2
def momentum : Measure Plane := ENNReal.ofReal ((2 * π)⁻¹ ^ 2) • volume
def density : ℝ≥0∞ := ENNReal.ofReal (4 * π)⁻¹

instance momentum_sfinite : SFinite momentum := by unfold momentum;infer_instance

theorem measurable_square : Measurable square := by unfold square;fun_prop

theorem area (r : ℝ) :
    volume (square ⁻¹' Iic r) = ENNReal.ofReal r * ENNReal.ofReal π := by
  rcases le_or_gt 0 r with h|h
  · have e : square ⁻¹' Iic r = Metric.closedBall (0 : Plane) (√r) := by
      ext p
      rw [mem_preimage,mem_Iic,Metric.mem_closedBall,dist_zero_right,
        Real.le_sqrt (norm_nonneg _) h]
      rfl
    rw [e,EuclideanSpace.volume_closedBall_fin_two,
      ←ENNReal.ofReal_pow (Real.sqrt_nonneg r),Real.sq_sqrt h]
  have e : square ⁻¹' Iic r = ∅ := by
    ext p
    exact iff_of_false (fun hp => h.not_ge ((sq_nonneg ‖p‖).trans hp)) (notMem_empty p)
  rw [e,measure_empty,ENNReal.ofReal_of_nonpos h.le,zero_mul]

theorem distribution (r : ℝ) :
    momentum.map square (Iic r) = density * ENNReal.ofReal r := by
  rw [Measure.map_apply measurable_square measurableSet_Iic,momentum,Measure.smul_apply,
    area,smul_eq_mul,mul_comm (ENNReal.ofReal r),←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  have e : (2*π)⁻¹^2 * π = (4*π)⁻¹ := by field_simp;ring
  rw [e,density]

theorem pushforward : momentum.map square = density • planeMeasure := by
  have hk (r : ℝ) : momentum.map square (Iic r) = (density • planeMeasure) (Iic r) := by
    rw [distribution,Measure.smul_apply,planeMeasure,Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi,Real.volume_Ioc,sub_zero,smul_eq_mul]
  have hf (r : ℝ) : momentum.map square (Iic r) ≠ ⊤ := by
    rw [distribution,density]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ioc' _ _ (fun _ b _ => ne_top_of_le_ne_top (hf b)
    (measure_mono Ioc_subset_Iic_self)) ?_
  intro a b hab
  rw [←Iic_diff_Iic,measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hf a),
    measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (by rw [←hk]; exact hf a),
    hk a,hk b]

end UV.HorizontalField.Cartesian
