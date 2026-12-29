import UV.RelativisticFlightSeaPrepare

/-! The excess over the two restricted vacua is positive after averaging over the common polar history. At a finite set of sites this is the tested product of the corresponding Gram kernels. -/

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

variable (v:State) (s:Finset Site)

theorem finite_split {J:Type} [DecidableEq J] (b:HilbertBasis J ℂ (fibre d))
    (q:M.History) (h:M.inside q.1):
    M.finiteForm D v s q=M.reflected (M.half.finiteAmp D v s) q*
      ∏ k∈s,M.gramBand D b k q:=by
  have a:M.chargedProduct D q s=
      M.half.chargedProduct D (M.segment false q) s*
      conj (M.half.chargedProduct D (M.segment true q) s)*(∏ k∈s,M.gramBand D b k q):=by
    rw [chargedProduct,chargedProduct,chargedProduct,map_prod,←Finset.prod_mul_distrib,
      ←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun k _=>M.split_band D b q h k)
  rw [finiteForm,finiteAmp,a]
  simp only [reflected,finiteAmp,entrance,if_true,M.edge_left,M.edge_right,map_mul,
    starRingEnd_self_apply]
  ring

def improvement (q:M.History):=M.finiteForm D v s q-M.reflected (M.half.finiteAmp D v s) q
def cushion (q:M.History):=M.roof v v (M.T*M.seaRate D) q+M.roof v v (M.half.T*M.seaRate D) q

theorem improvement_m:Measurable (M.improvement D v s):=
  (M.finiteForm_m D v s).sub (M.reflected_m (M.half.finiteAmp_m D v s))

theorem cushion_int:Integrable (M.cushion D v) M.geometry:=by
  obtain ⟨_,_,a⟩:=M.roof_bound (M.T*M.seaRate D)
  obtain ⟨_,_,b⟩:=M.roof_bound (M.half.T*M.seaRate D)
  exact (a v v).1.add (b v v).1

theorem improvement_bound:∀ᵐ q ∂M.geometry,‖M.improvement D v s q‖≤M.cushion D v q:=by
  filter_upwards [M.good_geo] with q h
  exact (norm_sub_le ..).trans (add_le_add (M.finiteForm_bd D v s q h) (M.cutForm_bd D v s q h))

theorem improvement_pos:positive (∫ q,M.improvement D v s q ∂M.geometry):=by
  obtain ⟨J,_,⟨b⟩⟩:=has_complex_basis (spinCount d)
  have a:=M.simultaneous D b s
  have c:M.improvement D v s=ᵐ[M.geometry]M.tested (M.half.finiteAmp D v s)
      (fun q=>(∏ k∈s,M.gramBand D b k q)-1):=by
    filter_upwards [M.good_geo] with q h
    rw [improvement,M.finite_split D v s b q h,tested,mul_sub,mul_one]
  have i:Integrable (M.improvement D v s) M.geometry:=
    (M.cushion_int D v).mono' (M.improvement_m D v s).aestronglyMeasurable
      (M.improvement_bound D v s)
  rw [integral_congr_ae c]
  exact a.1.2 _ (M.half.finiteAmp_m D v s) (i.congr c)

end Model

end UV.OpticalMoment
