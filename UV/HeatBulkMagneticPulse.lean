import UV.HeatBulkMagneticRealWave
import UV.HeatBulkMagneticProduct

/-! Factorization holds already on position space. Varying the carrier window leaves exactly one spatial smear in all measurements. -/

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
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)

theorem carrier_inner (q t:ℝ):⟪q,t⟫=q*t:=by rw [mul_comm];rfl

theorem split_inner (q t:ℝ) (k x:S):
    ⟪join q k,join t x⟫=q*t+⟪k,x⟫:=by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,carrier,carrier,PiLp.inner_apply]
  simp only [spatial,carrier_inner]

variable (u:Window ℝ) (g:Window S)
theorem term_join (t:ℝ) (x:S):
    (tensor u g).term (join t x) (join q k)=u.term t q*g.term x k:=by
  have h:(2*π) • join q k=join ((2*π)*q) ((2*π) • k):=
    (map_smul resolve.symm (2*π) (q,k)).symm
  simp only [Window.term,Window.cycles_eval,h,tensor_read,split_inner,
    carrier_inner,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add]
  simp only [mul_add,add_mul,Complex.exp_add]
  ring

theorem pulse_join (t:ℝ) (x:S):
    (tensor u g).pulse (join t x)=u.pulse t*g.pulse x:=by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Window.pulse_read,Window.pulse_read,Window.pulse_read,
    Window.inverse,Window.inverse,Window.inverse]
  rw [←split_volume.symm.integral_comp split.symm.measurableEmbedding]
  change (∫ z:Event,(tensor u g).term (join t x) (join z.1 z.2) ∂volume.prod volume)=_
  simp only [term_join]
  exact integral_prod_mul ..

end Magnetic
end Volume
end UV.HeatBulk
