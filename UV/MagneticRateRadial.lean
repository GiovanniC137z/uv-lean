import UV.MagneticRateRows
import UV.MagneticRateBudget
import UV.ExpandedRadialSpectralBasis

/-! Multiplication by a bounded positive radial rate in the actual
complex radial Green bases. Bounds hold almost everywhere on the radial
measure. The measure-zero endpoints require no assigned values. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedNormalWord UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity

structure RadialRate where
  κ : ℝ → ℝ
  lo : ℝ
  hi : ℝ
  positive : 0<lo
  ordered : lo≤hi
  measurable : AEStronglyMeasurable κ radialMeasure
  bounds : ∀ᵐ r ∂radialMeasure,κ r∈Icc lo hi

def defect (d : RadialRate) (r : ℝ) : ℂ := ↑(d.hi-d.κ r)

variable (d : RadialRate)

theorem defect_bound : ∀ᵐ r ∂radialMeasure,‖defect d r‖ ≤ d.hi-d.lo := by
  filter_upwards [d.bounds] with r hr
  rw [defect,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
  exact sub_le_sub_left hr.1 _

theorem defect_lp (f : ComplexRadialL2) :
    MemLp (fun r => defect d r*f r) 2 radialMeasure := by
  have hm : AEStronglyMeasurable (defect d) radialMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub d.measurable)
  exact (Lp.memLp f).mul' (memLp_top_of_bound hm _ (defect_bound d))

def radialLinear : ComplexRadialL2 →ₗ[ℂ] ComplexRadialL2 where
  toFun f := (defect_lp d f).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(defect_lp d (a+b)).coeFn_toLp,Lp.coeFn_add a b,
      Lp.coeFn_add ((defect_lp d a).toLp _) ((defect_lp d b).toLp _),
      (defect_lp d a).coeFn_toLp,(defect_lp d b).coeFn_toLp] with r h1 h2 h3 h4 h5
    rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(defect_lp d (c • a)).coeFn_toLp,Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((defect_lp d a).toLp _),(defect_lp d a).coeFn_toLp] with r h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul]
    ring

theorem radial_norm (f : ComplexRadialL2) :
    ‖radialLinear d f‖≤(d.hi-d.lo)*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(defect_lp d f).coeFn_toLp,defect_bound d] with r h1 h2
  rw [show radialLinear d f r=defect d r*f r from h1,norm_mul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

def radialDefect : ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  (radialLinear d).mkContinuous (d.hi-d.lo) (radial_norm d)

def basisAt (j : ℤ) : HilbertBasis (Slot j) ℂ ComplexRadialL2 :=
  complexRadialBasis (canonicalNormalWordSpectra.data j).basis

def conjugated : FamilyOp := fun j =>
  (basisAt j).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((radialDefect d).comp (basisAt j).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugated_bound (j : ℤ) : ‖conjugated d j‖≤d.hi-d.lo := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr d.ordered)
  intro v
  change ‖(basisAt j).repr (radialDefect d ((basisAt j).repr.symm v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (radial_norm d _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

def physical (d : RadialRate) : Medium where
  M := d.hi
  K := d.hi-d.lo
  D := d.hi-d.lo/2
  W := angularOp (conjugated d) (sub_nonneg.mpr d.ordered) (conjugated_bound d)
  norm_le := angularOp_norm _ _ _
  margin := by linarith [d.positive]
  decay := by linarith [d.positive]

def radialRow (j : ℤ) (v : ModeSpace) : ComplexRadialL2 :=
  (basisAt j).repr.symm (row j v)

theorem physical_defect (j : ℤ) (v : ModeSpace) :
    radialRow j ((physical d).W v)=radialDefect d (radialRow j v) := by
  change (basisAt j).repr.symm (row j (angularOp (conjugated d)
    (sub_nonneg.mpr d.ordered) (conjugated_bound d) v))=_
  rw [angularOp_row]
  exact (basisAt j).repr.symm_apply_apply _

end UV.HorizontalField
