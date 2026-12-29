import UV.HeatBulkTensor
import UV.HeatBulkSpectral

/-! A mathematical specification for the asserted covariance density. All inequalities refer to the same matrix on the full transverse subspace. -/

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

structure Bounds (M:Model) (p:V) (T:V→V→ℝ):Prop where
  symmetry:∀ v w,T v w=T w v
  bracket:∀ v,(‖p‖^2)⁻¹*M.low v p≤T v v ∧ T v v≤(‖p‖^2)⁻¹*M.high v p
  soft:‖p‖<M.r→∀ v,T v v≤(‖p‖^2)⁻¹*((1-M.c*M.e^2)*‖plane p v‖^2)
structure Spectrum (M:Model) (K:V→V→V→ℝ):Prop where
  measurable:Measurable (fun z:V×V×V=>K z.1 z.2.1 z.2.2)
  linear:∀ p,Bilinear (K p)
  even:∀ p v w,K (-p) v w=K p v w
  full:∀ᵐ p:V ∂volume,p≠0 ∧ M.Bounds p (K p)
theorem plane_neg (p:V):plane (-p) v=plane p v:=by
  simp only [plane_at,inner_neg_left,norm_neg,neg_div,neg_smul,smul_neg,neg_neg]
theorem low_neg (p:V):M.low v (-p)=M.low v p:=by simp only [low,plane_neg,modulation,norm_neg]
theorem high_neg (p:V):M.high v (-p)=M.high v p:=by simp only [high,plane_neg,modulation,norm_neg]

theorem Bounds.anisotropic {p:V} {T:V→V→ℝ} (b:Bounds M p T):
    symbol M.a M.δ true p*‖plane p v‖^2≤T v v ∧
    T v v≤symbol M.a M.δ false p*‖plane p v‖^2:=by
  have t:=b.bracket v
  simp only [symbol,low,high,modulation,if_true,Bool.false_eq_true,if_false] at t ⊢
  constructor
  · exact le_trans (le_of_eq (by ring)) t.1
  exact t.2.trans_eq (by ring)

end Model
end Volume
end UV.HeatBulk
