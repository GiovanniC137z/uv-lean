import UV.LocalNormalHeatShift
import UV.RigidSpatialCurrentKernel

/-! Two massive Euclidean clocks. With no extra time the multiplier is exp(-|d|ω), including d=0. Integrating one positive time supplies its exact factor 1/ω. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
inductive Clock
  | plain
  | green

namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

def extra:Clock→Measure ℝ
  | .plain=>Measure.dirac 0
  | .green=>volume.restrict (Ioi 0)

instance sigma:SigmaFinite c.extra:=by cases c <;> simp only [extra] <;> infer_instance

def measure:Measure R:=c.extra.prod (oqedMeasure 0)

instance finite:SigmaFinite c.measure:=by unfold measure;infer_instance

def coeff (m:ℝ):ℝ:=match c with
 | .plain => 1
 | .green => m⁻¹

def shift (d:ℝ) (r:R):ℝ:=(|d|+|r.1|)^2*|r.2|

theorem pos (d:ℝ) (r:R):0≤shift d r:=by unfold shift;positivity
theorem mono (d:ℝ) (r:R):shift 0 r≤shift d r:=by
  unfold shift
  rw [abs_zero]
  gcongr;positivity

theorem stable (a:ℝ) {m:ℝ} (p:0<m) (u:0≤a):
    (∫ s,exp (-(m^2)*(a^2*|s|)) ∂oqedMeasure 0)=exp (-m*a):=by
  have h:=oqedLaplace_nonnegative 0 ((m*a)^2) (sq_nonneg _)
  rw [zero_pow (by decide:2≠0),zero_add,zero_sub,sqrt_sq (by positivity),←neg_mul] at h
  refine Eq.trans ?_ h
  unfold laplace
  apply integral_congr_ae
  have e:∀ᵐ s ∂oqedMeasure 0,0<s:=by
    rw [ae_iff];simpa only [not_lt] using oqedMeasure_nonnegative_support 0
  filter_upwards [e] with s t
  rw [abs_of_pos t]
  congr 1;ring

theorem line {m:ℝ} (p:0<m):
    Integrable (fun r=>exp (-m*|r|)) c.extra ∧
    (∫ r,exp (-m*|r|) ∂c.extra)=c.coeff m:=by
  cases c with
  | plain=>simp [extra,coeff,integrable_dirac]
  | green=>
    have q:(fun x:ℝ=>exp (-m*|x|))=ᵐ[volume.restrict (Ioi 0)]
        (fun x=>x^0*exp (-m*x)):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
      rw [abs_of_pos h,pow_zero,one_mul]
    refine ⟨(exponential_natural_moment_integrable 0 p).congr q.symm,?_⟩
    rw [extra,integral_congr_ae q,exponential_natural_moment_integral _ p]
    simp [coeff]

end Clock
end UV.LocalNormal
