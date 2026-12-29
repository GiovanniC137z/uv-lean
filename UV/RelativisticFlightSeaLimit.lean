import UV.RelativisticFlightSeaCompare

/-! Pass to the unrestricted spatial product by common radial majorants on both the full and reflected half-slabs. No lower bound uniform in a mode cutoff is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable (D:PairSpecies d)

variable (v:State)
theorem amp_limit (q:M.History) (h:M.inside q.1):
    Tendsto (fun s=>M.finiteAmp D v s q) atTop (𝓝 (M.seaAmp D v q)):=
  (M.sea_product D q h).2.const_mul _

theorem reflected_limit (q:M.History) (h:M.inside q.1):
    Tendsto (fun s=>M.reflected (M.half.finiteAmp D v s) q) atTop
      (𝓝 (M.reflected (M.half.seaAmp D v) q)):=
  (M.half.amp_limit D v (M.segment false q) (M.cut_inside _ h false)).mul
    (Complex.continuous_conj.continuousAt.tendsto.comp
      (M.half.amp_limit D v (M.segment true q) (M.cut_inside _ h true)))

theorem sea_lower_int:Integrable (M.reflected (M.half.seaAmp D v)) M.geometry:=by
  obtain ⟨_,_,a⟩:=M.roof_bound (M.half.T*M.seaRate D)
  apply (a v v).1.mono' (M.reflected_m (M.half.seaAmp_m D v)).aestronglyMeasurable
  filter_upwards [M.good_geo] with q h
  exact le_of_tendsto' (M.reflected_limit D v q h).norm (fun s=>M.cutForm_bd D v s q h)

theorem sea_comparison:
    (∫ q,M.reflected (M.half.seaAmp D v) q ∂M.geometry).re≤(M.seaPair D v v).re ∧
    (M.seaPair D v v).im=0:=by
  have e:positive (∫ q,M.seaForm D v v q-M.reflected (M.half.seaAmp D v) q ∂M.geometry):=by
    apply positive_closure (l:=(atTop:Filter (Finset Site))) (M.improvement_pos D v)
    apply tendsto_integral_filter_of_dominated_convergence (M.cushion D v)
    · exact .of_forall fun s=>(M.improvement_m D v s).aestronglyMeasurable
    · exact .of_forall (M.improvement_bound D v)
    · exact M.cushion_int D v
    filter_upwards [M.good_geo] with q h
    exact ((M.amp_limit D v q h).mul_const _).sub (M.reflected_limit D v q h)
  rw [positive,integral_sub (M.sea_integrable D v v) (M.sea_lower_int D v),
    Complex.sub_re,Complex.sub_im,(M.reflected_positive (M.half.seaAmp_m D v)
      (M.sea_lower_int D v)).2,sub_zero,sub_nonneg] at e
  exact e

end Model

end UV.OpticalMoment
