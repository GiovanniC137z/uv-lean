import UV.CriticalWilsonSection

/-! Section jets are measurable before either Fourier sum is taken. Use the integral kernel entries and the finite determinant formula. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (t:DepthPoint)
variable (q:Finset WholeIndex)

theorem entry_meas (e : ℝ) (i j : q) :
    Measurable (fun X => sectionMatrix B.D (B.pos t) (B.held t X) q B.m e i j) := by
  have hk := spin_kernel_parameter (Y:=Sample) (A:=B.A t) (e:=fun _ => e) B.D.basis
    measurable_const (fun _ => (B.pos t)) measurable_const (base_meas B.D t.property.1 B.s)
    (fun X => (B.smooth t X).continuous)
  have hr := one_kernel_measurable (spinVolume B.D.basis)
    (fun X => fullKernel B.D.basis (B.pos t) e (B.held t X).ha) hk
    (spinBasis B.D 4 i.val) (spinBasis B.D 4 j.val)
  simp only [sectionMatrix,Matrix.add_apply,hsSection,fourierSection,table_read,inner_smul_right]
  exact measurable_const.add (measurable_const.mul hr)

theorem box_meas (e : ℝ) : Measurable (fun X => B.boxSource v w t q X e) := by
  classical
  let U := leftTest (spinBasis B.D 4) q v
  let T := rightTest (spinBasis B.D 4) q (fun i => (B.m:ℂ)⁻¹ • w i)
  let M := fun X => fromBlocks (sectionMatrix B.D (B.pos t) (B.held t X) q B.m e) T (-U) 0
  have he (X) : B.boxSource v w t q X e = (M X).det :=
    cut_determinant B.D (B.pos t) (B.held t X) (B.per t X) v w q B.m e
  have hr (i j) : Measurable (fun X => M X i j) := by
    cases i <;> cases j
    · exact B.entry_meas t q e _ _
    all_goals exact measurable_const
  simp only [he,Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_prod _ fun _ _ => hr _ _)

end Chords
end UV.CriticalWilson
