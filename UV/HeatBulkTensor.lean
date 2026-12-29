import UV.HeatBulkEvenDensity
import UV.HeatBulkRadialPrice

/-! Bilinearity and measurability of the real covariance symbol, including measurable momentum-dependent polarizations. No rotational ansatz for the photon state is used. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
namespace Model
variable (M:Model) (B:Box)
open Fourier
variable (k:MeanZeroMode) (v w:V)
set_option synthInstance.maxHeartbeats 150000

theorem lin_left (D:Table) (s:ℝ) (u:V):contract D (s • v+u) w=s*contract D v w+contract D u w:=by
  simp only [contract,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_assoc,Finset.mul_sum]
theorem lin_right (D:Table) (s:ℝ) (u:V):contract D v (s • w+u)=s*contract D v w+contract D v u:=by
  simp only [contract,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mul_add,add_mul,Finset.sum_add_distrib,
    mul_assoc,Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>
    mul_left_comm ..)

def Bilinear (T:V→V→ℝ):Prop:=
  ∀ (s:ℝ) (u v w:V),T (s • u+v) w=s*T u w+T v w ∧ T w (s • u+v)=s*T w u+T w v
theorem symm_linear (D:V→Table) (p:V):Bilinear (symmetrize D p):=by
  intro s u v w
  simp only [symmetrize,lin_left,lin_right]
  constructor <;> ring

theorem contract_m {X:Type} [MeasurableSpace X] {f g:X→V} {d:X→Table}
    (h:∀ j,Measurable (fun x=>d x j)) (a:Measurable f) (b:Measurable g):
    Measurable (fun x=>contract (d x) (f x) (g x)):=by
  unfold contract
  refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
  exact (((EuclideanSpace.proj i:V→L[ℝ] ℝ).continuous.measurable.comp a).mul
    ((EuclideanSpace.proj j:V→L[ℝ] ℝ).continuous.measurable.comp b)).mul (h _)
theorem symm_m {D:V→Table} (h:∀ j,Measurable (fun p=>D p j)):
    Measurable (fun z:V×V×V=>symmetrize D z.1 z.2.1 z.2.2):=by
  unfold symmetrize
  exact (measurable_fst.norm.pow_const 2).inv.mul
    (((contract_m (d:=fun z:V×V×V=>D z.1) (fun j=>(h j).comp measurable_fst)
      measurable_snd.fst measurable_snd.snd).add
    (contract_m (d:=fun z:V×V×V=>D (-z.1)) (fun j=>(h j).comp measurable_fst.neg)
      measurable_snd.fst measurable_snd.snd)).div_const 2)

end Model
end Volume
end UV.HeatBulk
