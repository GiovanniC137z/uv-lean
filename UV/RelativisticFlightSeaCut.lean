import UV.RelativisticFlightSeaVacuum
import UV.RelativisticFlightSeaGram
import UV.RelativisticFlightSeaTensor

/-! For every finite set of retained spatial momenta the determinant splits into two half-slab products and a product of mixed Gram determinants. The kinetic rate on each pair of halves is the actual massive rate at that site. -/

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

theorem pair_cut (r:Bool) (q:M.History) (h:M.inside q.1) (k:Site):
    (M.particle k).halved (M.pairEntry D q k) r (M.half.pairEntry D (M.segment r q) k):=by
  intro t ht x y
  have b:t∈Icc 0 M.half.T:=Ioo_subset_Icc_self ht
  change M.spinAmplitude D q k (M.foldTime r t) x y=
    M.half.spinAmplitude D (M.segment r q) k t x y
  have c:M.half.admitsPair D=M.admitsPair D:=rfl
  have e:M.half.inside (M.segment r q).1:=M.cut_inside _ h r
  rw [spinAmplitude,spinAmplitude,c,foldTime,M.clip_self (M.toward r b),M.half.clip_self b]
  simp only [h,e,and_true,shift,M.segment_angle r q b]
  have z:(M.segment r q).1.val t=q.1.val (if r then M.T-t else t):=M.cut_val _ _ b
  rw [z];rfl

abbrev fibre (d:ℕ):=Lp ℂ 2 (spinCount d)
def scatter (k:Site) (q:M.History):fibre d→L[ℂ]fibre d:=
  (M.particle k).relay (spinCount d) (M.pairEntry D q k) (M.filmBasis d)
variable {J:Type} [Countable J] [DecidableEq J] (b:HilbertBasis J ℂ (fibre d))
include b
omit [DecidableEq J] in
theorem scatter_m (k:Site):Action (M.scatter D k):=
  (M.particle k).relay_action (spinCount d) (M.filmBasis d) b
    (M.pair_family D (k:=fun _=>k) measurable_id measurable_const)
omit [Countable J] [DecidableEq J] in
theorem scatter_sq (k:Site) (q:M.History):Summable (fun i=>‖M.scatter D k q (b i)‖^2):=
  (M.particle k).relay_square (spinCount d) _ (M.filmBasis d) b

def gramBand (k:Site) (q:M.History):=
  mixed b (M.half.scatter D k (M.segment false q)) (M.half.scatter D k (M.segment true q))

omit [Countable J] in
theorem split_band (q:M.History) (h:M.inside q.1) (k:Site):
    M.bandDet D q k=M.half.bandDet D (M.segment false q) k*
      conj (M.half.bandDet D (M.segment true q) k)*M.gramBand D b k q:=
  (M.particle k).reflected_slab (spinCount d) _ _ _ (M.filmBasis d)
    (M.half.filmBasis d) b (M.pair_cut D false q h k) (M.pair_cut D true q h k)

theorem simultaneous (s:Finset Site):M.backed (fun q=>(∏ k∈s,M.gramBand D b k q)-1):=by
  apply M.backed_product
  intro k
  have p:=M.extra_preserves b (M.half.scatter D k)
    (M.half.scatter_m D b k) (M.half.scatter_sq D b k)
  exact ⟨p.1,_,p.2⟩

end Model

end UV.OpticalMoment
