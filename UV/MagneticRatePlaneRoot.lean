import UV.MagneticRatePlaneOperator
import UV.MagneticRatePlaneFactor

/-! The mixed heat integral in one field plane and one free plane, followed by the response at any root. The zero-field term always uses both Cartesian planes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

abbrev Mixed := (ℕ × Plane) × ℝ

def levels : Measure (ℕ × Plane) := Measure.count.prod momentum
instance levels_sfinite : SFinite levels := by unfold levels;infer_instance

def joint : Measure Mixed := levels.prod volume

variable (d : RadialRate) (x : ℝ) {b t : ℝ}

def diagonal (b t : ℝ) : Mixed → NOp :=
  lifted b x Prod.fst (fun p => fibre (physical d) (level b p.1 + square p.2) t)

/-- This includes the sum over all levels, the free Cartesian plane, and the
wave number in the chosen Landau gauge. -/
theorem diagonal_integral (hb : b ≠ 0) (ht : 0 < t) :
    Integrable (diagonal d x b t) joint ∧
    (∫ z,diagonal d x b t z ∂joint) = magnetic d b t :=
  joint_factor (μ := levels) x hb measurable_fst (magnetic_integrable d hb ht).1

def root (b t : ℝ) : NOp :=
  free d t - if b = 0 then free d t else ∫ z,diagonal d x b t z ∂joint

theorem root_eq (ht : 0 < t) (b : ℝ) : root d x b t = lossOp (physical d) b t := by
  rw [←identify d ht b,root,response]
  split_ifs with hb
  · exact sub_self _
  rw [(diagonal_integral d x hb ht).2]

theorem homogeneous (ht : 0 < t) (y b : ℝ) : root d x b t = root d y b t := by
  rw [root_eq d x ht,root_eq d y ht]

theorem root_quadratic (ht : 0 < t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • root d x b t) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) := by
  simp_rw [root_eq d x ht]
  exact physical_quadratic d ht

end UV.HorizontalField.Cartesian
