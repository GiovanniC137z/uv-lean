import UV.MagneticConversionRoot
import UV.MagneticConversionSupport

/-! An exact lower bound on every exterior momentum cut, even for superpositions with unbounded occupied particle number. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
namespace Free
variable (F:Free μ)

def Outside (v:X) (t:ℝ):Prop:= F.Away v {p| ‖p‖<t}

theorem outside_smul {v:X} {t:ℝ} (h:F.Outside v t) (b:ℝ):F.Outside (b • v) t:=by
  filter_upwards [h,Lp.coeFn_smul b v] with x g p hx
  rw [p,Pi.smul_apply,g hx,smul_zero]

theorem kinetic {u z:X} {t:ℝ} (e:F.Root u z) (h:F.Outside u t):
    t*‖u‖^2≤‖z‖^2:=by
  rw [lp_sq u,lp_sq z,←integral_const_mul]
  have k (v:X):Integrable (fun x=>‖v x‖^2) μ:=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  apply integral_mono_ae ((k u).const_mul t) (k z)
  filter_upwards [e,h] with x a b
  rw [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (F.nonneg x)]
  by_cases d:‖F.P x‖<t
  · simp [b d]
  exact mul_le_mul_of_nonneg_right ((le_of_not_gt d).trans (F.floor x)) (sq_nonneg _)

end Free
end UV.Conversion
