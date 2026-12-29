import UV.HeatBulkLoopGrid
import UV.HeatBulkSign

/-! Joint continuum limit for quantized momenta, with variable transverse polarization. The integrable estimate does not depend on the polarization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell UV.ThermalTrace UV.MarkedRay
open scoped Matrix.Norms.L2Operator ContDiff Classical
namespace Soft
local notation "V" => OSFourSpace
variable {m a:ℝ} (hm:0<m) (ha:0<a)
open Volume.Lattice UV.OpticalMoment.Model.Tower

open Periodic

theorem packet_sum {R:ℝ} (hr:0<R) (hR:1≤R):
    Summable (fun k=>normalPacketWeight ((physical hr).mom k)):=by
  have h:Integrable (fun k=>shell (snap R k)):=by
    apply (shell_int.const_mul 15625).mono'
    · exact ((show Continuous shell by unfold shell;fun_prop (disch:=first | positivity | (intro; positivity))).measurable.comp
        (snap_m R)).aestronglyMeasurable
    exact ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (by unfold shell;positivity)];exact shell_snap hR _
  have t:=(sum_grid hr shell h).summable
  rw [summable_mul_left_iff (by positivity:(1/R)^4≠0)] at t
  simpa only [normalPacketWeight,shell,one_div] using t

def fromGrid (m a R:ℝ) (u:ConeUnitDirection) (p:V):=
  ∫ k,thermalResponse m a u p (snap R k)
include hm ha in
theorem fromGrid_limit {R:ℕ→ℝ} (hR:Tendsto R atTop atTop)
    {v:ℕ→ConeUnitDirection} {u:ConeUnitDirection} (hu:Tendsto v atTop (𝓝 u))
    {q:ℕ→V} {p:V} (hp:Tendsto q atTop (𝓝 p)):
    Tendsto (fun n=>fromGrid m a (R n) (v n) (q n)) atTop (𝓝 (∫ k,thermalResponse m a u p k)):=by
  obtain ⟨C,z,b⟩:=all_bound hm ha (show 0≤‖p‖+1 by positivity)
  unfold fromGrid
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun n k=>thermalResponse m a (v n) (q n) (snap (R n) k))
    (fun k=>C*(15625*shell k)) ?_ ?_ ((shell_int.const_mul _).const_mul _) ?_
  · exact Eventually.of_forall fun n=>((response_continuous hm ha (v n)).measurable.comp
      ((measurable_const (a:=q n)).prodMk (snap_m (R n)))).aestronglyMeasurable
  rotate_left
  · filter_upwards with k
    have r:=hu.prodMk_nhds (hp.prodMk_nhds ((snap_limit k).comp hR))
    have w:=((joint hm ha).tendsto (u,p,k)).comp r
    simpa only [Function.comp_def] using w
  filter_upwards [hR.eventually (eventually_ge_atTop 1),
    hp.norm.eventually (gt_mem_nhds (show ‖p‖<‖p‖+1 by linarith))] with n r h
  exact ae_of_all _ fun k=>(b (v n) (q n) (snap (R n) k) (le_of_lt h)).trans
    (mul_le_mul_of_nonneg_left (shell_snap r k) z)

end Soft
end UV.HeatBulk
