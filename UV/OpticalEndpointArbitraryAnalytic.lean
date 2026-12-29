import UV.OpticalEndpointArbitraryPolygon
import UV.ExpandedFredholmAnalyticInjective
import UV.ExpandedFredholmAnalyticAdjoint

/-! An entire determinant of the Schur product. Only the trace expansion near zero uses a contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open SlabKernel UV.ExpandedFredholm
variable {H I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b:HilbertBasis I ℂ H) (V U:H→L[ℂ] H)

omit [CompleteSpace H] in
theorem scale_square (h:Summable (fun i=>‖U (b i)‖^2)) (z:ℂ) :
    Summable (fun i=>‖(z • U) (b i)‖^2) := by
  simpa only [ContinuousLinearMap.smul_apply,norm_smul,mul_pow] using h.mul_left (‖z‖^2)

theorem scale_trace (n:ℕ) (z:ℂ) :
    schurCycleTrace b V (z • U) n=z^(n+1)*schurCycleTrace b V U n := by
  rw [schurCycleTrace,schurCycleTrace,←tsum_mul_left]
  refine tsum_congr fun i=>?_
  rw [smul_mul_assoc,smul_pow,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,map_smul,inner_smul_right,inner_smul_right,pow_succ,mul_assoc]

variable [DecidableEq I]
def characteristic (z:ℂ) :=
  schurNuclearDet (fun i=>V.adjoint (b i)) (fun i=>z • U (b i))

theorem characteristic_series
    (hv:Summable (fun i=>‖V (b i)‖^2)) (hu:Summable (fun i=>‖U (b i)‖^2))
    {z:ℂ} (hs:‖V‖*(‖z‖*‖U‖)<1) :
    characteristic b V U z=Complex.exp
      (-(∑' n:ℕ,z^(n+1)*schurCycleTrace b V U n/((n:ℂ)+1))) := by
  have h:‖V‖*‖z • U‖<1:=by rw [norm_smul];exact hs
  have u:=scale_square b U hu z
  have t:=(twoBand_hilbert_schmidt_det_limit b V (z • U) (square_adjoint_columns b V hv) u h).2
  have a:=(twoBand_fredholm_independent_sections b b V (z • U) hv u).comp tendsto_atTop_diagonal
  exact tendsto_nhds_unique a (by simpa only [scale_trace] using t)

theorem characteristic_nonzero
    (hv:Summable (fun i=>‖V (b i)‖^2)) (hu:Summable (fun i=>‖U (b i)‖^2))
    (z:ℂ) (inj:Function.Injective (fun x=>x-z • U (V x))) :
    characteristic b V U z≠0 := by
  have d:=nuclear_product b V (z • U) hv (scale_square b U hu z)
  have p:nuclearOperator (fun i=>V.adjoint (b i)) (fun i=>(z • U) (b i))=
      (z • U).comp V:=d.2.tsum_eq
  apply nuclear_det_ne_zero_of_injective _ _ d.1
  rw [p]
  exact inj


end AllStrength

end UV.OpticalMoment
