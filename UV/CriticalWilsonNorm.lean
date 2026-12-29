import UV.CriticalWilsonInput

/-! The quadratic Cameron–Martin cost and the scalar counter-shift of any physical probe, with the variance-one-half slots of the common Gaussian. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}
variable {D}

open UV.HeatLinkProbe

theorem Rapid.energy_sum (h:Rapid D Y):
    HasSum (fun k:MeanZeroMode=>‖D.mom k‖^2/2*‖Y k‖^2) (shiftNorm (lift D Y)):=by
  have u:=h.lift_ok.square
  have e (k:MeanZeroMode):(∑ j:Fin 2 × Fin 4,lift D Y (k,j)^2)=‖D.mom k‖^2/2*‖Y k‖^2:=by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,lift,if_true,one_ne_zero,if_false,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,add_zero,
      EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,mul_pow,div_pow,
      Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Finset.mul_sum]
  simpa only [shiftNorm,u.tsum_prod,tsum_fintype,e] using u.prod.hasSum

theorem Rapid.compensation (h:Rapid D Y) {K:Data} (g:Rapid D K) (d:Transverse D K):
    HasSum (fun k=>⟪Y k,K k⟫) (pairing (current D Y) (lift D K)):=by
  have u:=h.current_ok.pairs g.lift_ok
  simpa only [pairing,u.tsum_prod,tsum_fintype,current_pair,d.lift_boundary] using u.prod.hasSum

end Modes
end UV.CriticalWilson
