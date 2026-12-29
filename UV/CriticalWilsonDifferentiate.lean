import UV.CriticalWilsonSampled
import UV.CriticalWilsonOscillation

/-! Termwise directional derivative of the physical transverse sample. The summable majorant is pathwise and uniform on the entire covering space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

variable (s:ℝ) (j:Fin 4) (X:Sample)

def modeF (r:ℝ) (k:MeanZeroMode) (x:V):=
    FlatPhoton.read D r (osAxis j) X k * (s*wave k ⟪D.mom k,x⟫)
def modeD (r:ℝ) (k:MeanZeroMode) (x:V):V →L[ℝ] ℝ:=
    FlatPhoton.read D r (osAxis j) X k • (s • transversal D k x)
def modeM (r:ℝ) (k:MeanZeroMode):=
    |s| * ‖D.map‖ * (√2*(latticeFrequency k.val^1*|FlatPhoton.read D r (osAxis j) X k|))

include hr in
theorem modeM_sum : Summable (modeM D s j X r):=(cost D hr _ X 1).mul_left _

theorem modeD_bound (k:MeanZeroMode) (x:V):‖modeD D s j X r k x‖ ≤ modeM D s j X r k:=by
  rw [modeD,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have m:=(transversal_le D k x).trans (mul_le_mul_of_nonneg_left (D.upper k) (sqrt_nonneg _))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (abs_nonneg _))
    (abs_nonneg _)).trans_eq
  unfold modeM
  ring

include hr in
theorem differentiated (x:V) (u:UnitVector V): HasSum
    (fun k=>FlatPhoton.read D r (osAxis j) X k * (s*transversal D k x u.val))
    (fderiv ℝ (field D s r X) x u.val j):=by
  have d (k:MeanZeroMode) (y:V):HasFDerivAt (modeF D s j X r k) (modeD D s j X r k y) y:=
    ((wave_fder D k y).const_smul s).const_smul (FlatPhoton.read D r (osAxis j) X k)
  have h:=hasFDerivAt_tsum (modeM_sum D hr s j X) d (modeD_bound D s j X)
    (x₀:=x) (field_series D hr s j X x).summable x
  let P:V →L[ℝ] ℝ := EuclideanSpace.proj j
  have f:(fun y=>∑' k,modeF D s j X r k y)=P ∘ field D s r X:=
    funext fun y=>(field_series D hr s j X y).tsum_eq
  rw [f] at h
  have g:=P.hasFDerivAt.comp x ((smooth D s hr X).differentiable (by simp) x).hasFDerivAt
  have a:=h.unique g
  have u₀:=Summable.of_norm_bounded (modeM_sum D hr s j X) (fun k=>modeD_bound D s j X (r:=r) k x)
  have hsum:=u₀.hasSum
  rw [a] at hsum
  exact hsum.mapL (ContinuousLinearMap.apply ℝ ℝ u.val)


end UV.CriticalWilson
