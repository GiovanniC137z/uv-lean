import UV.HeatBulkLineField
import UV.HeatBulkLoopLimit
import UV.HeatBulkRealHessian

/-! Identification of the exact physical log Hessian on a single real plane, with no exclusion of the internal zero mode. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open Matrix UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.NextCurvatureLaw
open UV.ThermalTrace
open scoped Matrix.Norms.L2Operator Classical
namespace Soft.Line
local notation "V" => OSFourSpace
open Periodic Harmonics UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m)
variable (k:MeanZeroMode) (u:ConeUnitDirection)

open Volume
include hm ha hR in
theorem pure_log :
    hess ha m (pure hr k u) =
    ∑ i:Bool, 1/2 * ∑' j,thermalResponse m a u (beams (source hr k u) i) ((physical hr).mom j):=by
  let F:=pure hr k u
  have h:=real_response_limit (source hr k u) (component k) u rfl ha (packet_sum hr hR) hm
  have g:=response_limit (physical hr) ha F.toField F.periodic F.smooth hm _ _ _ (plane hr k u)
  have e:=tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp g) h
  exact (log_second (weight_smooth (m:=m) ha F) (fun _=>(weight_pos ha _ m F).ne')).symm.trans e

open Volume.Lattice
include hm ha hR in
theorem loop (p:V):
    (1/R)^4*(∑' j,thermalResponse m a u p ((physical hr).mom j))=fromGrid m a R u p:=by
  obtain ⟨C,z,b⟩:=all_bound hm ha (norm_nonneg p)
  rw [←tsum_mul_left]
  apply (sum_grid hr (thermalResponse m a u p) _).tsum_eq
  apply ((shell_int.const_mul 15625).const_mul C).mono'
  · exact ((response_continuous hm ha u).measurable.comp
      ((measurable_const (a:=p)).prodMk (snap_m R))).aestronglyMeasurable
  exact ae_of_all _ fun j=>(b u p (snap R j) le_rfl).trans
    (mul_le_mul_of_nonneg_left (shell_snap hR j) z)

end Soft.Line
end UV.HeatBulk
