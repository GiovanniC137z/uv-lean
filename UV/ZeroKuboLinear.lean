import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboPrepare
import UV.ZeroKuboRegularity

/-! The finite readout is real-linear in the original Gaussian coordinates and continuous in the uniform spatial norm. -/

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


variable {R : ℝ} (hr : 0<R) (a : ℝ) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (X Y : Slots I → ℝ)

omit [Fintype I] in
theorem input_add (i : I) : input (X+Y) i=input X i+input Y i := by ext;rfl
omit [Fintype I] in
theorem input_sub (i : I) : input (X-Y) i=input X i-input Y i := by ext;rfl

theorem finite_add (p : V) :
    (finiteField hr a k (X+Y)).A p = (finiteField hr a k X).A p + (finiteField hr a k Y).A p := by
  simp only [finiteField,waves,wave,feeds,input_add,loadMode,map_add,smul_add,Finset.sum_add_distrib]

theorem finite_sub (p : V) :
    (finiteField hr a k (X-Y)).A p = (finiteField hr a k X).A p - (finiteField hr a k Y).A p := by
  simp only [finiteField,waves,wave,feeds,input_sub,loadMode,map_sub,smul_sub,Finset.sum_sub_distrib]

omit [Fintype I] in
theorem feed_cont (i : I) : Continuous (fun Z => feeds hr a k Z i) := by
  have h : Continuous (fun Z => input Z i) := by
    unfold input
    fun_prop
  unfold feeds loadMode
  exact continuous_const.smul ((transverse (k i)).continuous.comp h)

theorem finite_uniform :
    UniformField (finiteField hr a k) (𝓝 X) (finiteField hr a k X) := by
  let Z := feeds hr a k
  let g (Y : Slots I → ℝ) := ∑ i, ‖realTorusMode (k i)‖*‖Z Y i-Z X i‖
  have hg : Continuous g :=
    continuous_finset_sum _ fun i _ =>
      continuous_const.mul (((feed_cont hr a k i).sub continuous_const).norm)
  have hx : g X=0 := by simp [g]
  intro c hc
  filter_upwards [(hg.tendsto X).eventually (gt_mem_nhds (hx.trans_lt hc))] with Y hY
  intro x
  apply le_trans _ hY.le
  change ‖wave R k (Z Y) x - wave R k (Z X) x‖≤_
  rw [wave,wave,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (shape_bound ..) (norm_nonneg _)

end UV.SlabPhoton.Harmonics
