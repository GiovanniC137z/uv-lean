import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboInfinite

/-! These finite fields are exactly the signed real Fourier finiteReadout sums of the uncut connection. The same samples, axes and scale occur on the two sides. -/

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


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R) (a : ℝ) (X : Sample) (s : Finset MeanZeroMode)

def truncated (hr : 0<R) (a : ℝ) (s : Finset MeanZeroMode) (X : Sample) :=
  finiteField hr a (fun k : s => k.val) (cut s X)

theorem axis_read (i : Fin 4) (x : V) : ⟪(osAxis i).val,x⟫=x i := by
  simp [osAxis,PiLp.inner_apply,RCLike.inner_apply,EuclideanSpace.single_apply,mul_ite]

theorem input_scaled (k : s) :
    input (cut s X) k =
      sqrt 2 • (WithLp.toLp 2 (fun j => X (slot k j)) : V) := by
  ext j
  rfl

theorem load_scaled (k : s) :
    loadMode hr a k (input (cut s X) k) =
    (normalize hr * screen a R k) • boundaryVector k X := by
  rw [input_scaled,loadMode,map_smul,smul_smul,boundaryVector,frequency_norm,smul_smul]
  congr 1
  ring

theorem read_scaled (hX : X∈regularSet) (k : s) (i : Fin 4) :
    loadMode hr a k (input (cut s X) k) i =
    normalize hr * readCoefficient (a/R) k (osAxis i) X := by
  rw [load_scaled,PiLp.smul_apply,smul_eq_mul,readCoefficient,
    polarization_mode,axis_read,screen]
  simp only [UV.HeatLinkMaxwell.sample,if_pos hX,mul_assoc]

def finiteReadout (a R : ℝ) (X : Sample) (i : Fin 4) (s : Finset MeanZeroMode) :=
  ∑ k∈s,term (a/R) (osAxis i) X k

theorem finite_read (hX : X∈regularSet) (x : V) (i : Fin 4) :
    (truncated hr a s X).A x i = normalize hr * finiteReadout a R X i s (chart R x) := by
  change EuclideanSpace.proj (𝕜:=ℝ) i
    (∑ k : s,shape R k x • loadMode hr a k (input (cut s X) k)) = _
  rw [map_sum,finiteReadout]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ,ContinuousMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (shape R k.1 x • loadMode hr a k.1 (input (cut s X) k)) i = _
  rw [PiLp.smul_apply,smul_eq_mul,read_scaled hr a X s hX]
  simp only [term,ContinuousMap.smul_apply,smul_eq_mul,shape]
  ring

end UV.SlabPhoton.Harmonics
