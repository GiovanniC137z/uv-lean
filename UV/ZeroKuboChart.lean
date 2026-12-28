import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboMoves

/-! The spatial period is 2πR. Pullback to the dimensionless Haar torus, including its normalization, is proved on the physical fundamental domain. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R : ℝ} (hr : 0<R)
def chart (R : ℝ) (x : V) := coverPoint (R⁻¹ • x)
def vol (hr : 0<R) := (cellVolume (frame hr)).real univ
theorem vol_pos : 0<vol hr := cell_pos (frame hr)

theorem chart_add (R : ℝ) (x y : V) : chart R (x+y)=chart R x+chart R y := by
  funext j
  simp only [chart,smul_add,coverPoint,PiLp.add_apply,AddCircle.coe_add,Pi.add_apply]

theorem chart_cont (R : ℝ) : Continuous (chart R) := by
  apply continuous_pi
  intro j
  apply (AddCircle.continuous_mk' (2*π)).comp
  change Continuous (fun x : V => (R⁻¹ • x) j)
  fun_prop

theorem chart_period (w : Net (frame hr)) (x : V) : chart R ((w:V)+x)=chart R x := by
  rw [chart_add]
  have he : chart R (w:V)=0 := by
    funext j
    obtain ⟨n,hn⟩ := grid hr w j
    change (((R⁻¹ • (w:V)) j:ℝ):AddCircle (2*π))=0
    rw [PiLp.smul_apply,smul_eq_mul,hn,
      show R⁻¹*((n:ℝ)*(2*π*R))=n • (2*π) by rw [zsmul_eq_mul];field_simp,
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [he,zero_add]

include hr in
theorem chart_onto (X : Torus) : ∃ x : V,chart R x=X := by
  have h (j : Fin 4) : ∃ r : ℝ,(r:AddCircle (2*π))=X j :=
    QuotientAddGroup.mk_surjective _
  choose r hr' using h
  refine ⟨R • (WithLp.toLp 2 r:V),?_⟩
  rw [chart,inv_smul_smul₀ hr.ne']
  exact funext hr'

end UV.SlabPhoton.Harmonics
