import UV.CriticalWilsonJointBudget
import UV.CriticalWilsonGraphAbsolute

/-! Joint measurability in the radial depth and in the same Maxwell sample for all spin sections and probe insertions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}

variable (q : Finset WholeIndex)
local notation "Z" => (DepthPoint × Sample)

theorem joint_entry_meas (e : ℝ) (i j : q) :
    Measurable (fun z : Z => sectionMatrix B.D (B.pos z.1) (B.held z.1 z.2) q B.m e i j) := by
  have hw : Measurable (fun z : Z => B.σ z.1) := by
    unfold σ HeatLinkMarks.width
    fun_prop
  have ha : Measurable (Function.uncurry (fun z : Z => B.A z.1 z.2)) :=
    field_joint_measurable B.D B.s
  have hk := spin_kernel_parameter (Y:=Z) (A:=fun z => B.A z.1 z.2) (e:=fun _ => e)
    B.D.basis hw (fun z => B.pos z.1) measurable_const ha
    (fun z => (B.smooth z.1 z.2).continuous)
  have hr := one_kernel_measurable (spinVolume B.D.basis)
    (fun z : Z => fullKernel B.D.basis (B.pos z.1) e (B.held z.1 z.2).ha) hk
    (spinBasis B.D 4 i.val) (spinBasis B.D 4 j.val)
  simp only [sectionMatrix,Matrix.add_apply,hsSection,fourierSection,table_read,inner_smul_right]
  exact measurable_const.add (measurable_const.mul hr)

theorem joint_box_meas (e : ℝ) :
    Measurable (fun z : Z => B.boxSource v w z.1 q z.2 e) := by
  let U := leftTest (spinBasis B.D 4) q v
  let T := rightTest (spinBasis B.D 4) q (fun i => (B.m:ℂ)⁻¹ • w i)
  let M (z : Z) := fromBlocks (sectionMatrix B.D (B.pos z.1) (B.held z.1 z.2) q B.m e) T (-U) 0
  have he (z : Z) : B.boxSource v w z.1 q z.2 e = (M z).det :=
    cut_determinant B.D (B.pos z.1) (B.held z.1 z.2) (B.per z.1 z.2) v w q B.m e
  have hr (i j) : Measurable (fun z => M z i j) := by
    cases i <;> cases j
    · exact B.joint_entry_meas q e _ _
    all_goals exact measurable_const
  simp only [he,Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_prod _ fun _ _ => hr _ _)

variable (G : Ground)

def sampleBox (J : Sample → ℂ) (n : ℕ) (i : Boxes) (z : Z) :=
  G.rho z.1 • (response (B.boxSource v w z.1 (spinBox i.1)
    (truncate (symmetricModes i.2) z.2)) n * J z.2)

theorem sampleBox_meas (h : Insert J) (n : ℕ) (i : Boxes) :
    Measurable (B.sampleBox v w G J n i) := by
  have hr := measurable_jet (fun z : Z => B.box_smooth v w z.1 (spinBox i.1) z.2)
    (B.joint_box_meas v w (spinBox i.1)) n 0
  have ht : Measurable (fun z : Z => (z.1,truncate (symmetricModes i.2) z.2)) :=
    measurable_fst.prodMk ((truncate_meas _).comp measurable_snd)
  exact (G.continuous.measurable.comp measurable_fst).smul
    (((hr.comp ht).div_const _).mul (h.meas.comp measurable_snd))

end UV.CriticalWilson.Chords
