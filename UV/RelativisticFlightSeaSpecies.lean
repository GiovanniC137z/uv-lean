import UV.RelativisticFlightSeaSymbol

/-! Construction of the unmarked matrix from the very same scalar and unit-direction spin heat symbols used for the differentiated kernels. Each entry has a separate sector angular character and a bounded linear component map. -/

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

open UV.FixedShell
variable (l:Fin d→Fin d→ℤ) (H:Fin d→Fin d→M.HeatChannel)
def noAxis:Directions 0:=Fin.elim0

def originalHop (r:ℝ) (x:S) (i j:Fin d):=(H i j).derivative r noAxis x
theorem original_m:Measurable (fun z:ℝ × S × Fin d × Fin d=>
    M.originalHop H z.1 z.2.1 z.2.2.1 z.2.2.2):=by
  have b (i j:Fin d):Measurable (fun p:ℝ × S=>M.originalHop H p.1 p.2 i j):=by
    simp only [originalHop,HeatChannel.exact_factor,pow_zero,one_mul]
    exact (H i j).reduced_m (fun _:Unit=>noAxis) measurable_fst measurable_snd
      (i:=fun _=>()) measurable_const
  have c:Measurable (fun z:(ℝ × S) × Fin d × Fin d=>
      M.originalHop H z.1.1 z.1.2 z.2.1 z.2.2):=
    measurable_from_prod_countable_left fun p=>b p.1 p.2
  exact c.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

def assembled:PairSpecies d where
  shift:=l
  value:=M.originalHop H
  m:=M.original_m H
  C:=∑ i,∑ j,(H i j).jetCost 0
  nn:=Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>HeatChannel.jet_nn ..

theorem original_admitted:M.admitsPair (M.assembled l H):=by
  intro r hr x i j
  simp only [assembled,originalHop,HeatChannel.exact_factor,pow_zero,one_mul]
  refine ((H i j).jet_bound hr.1 noAxis x).trans
    (mul_le_mul_of_nonneg_right ?_ (M.envelope_nn ..))
  exact (Finset.single_le_sum (f:=fun j=>(H i j).jetCost 0)
    (fun _ _=>HeatChannel.jet_nn ..) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun i=>∑ j,(H i j).jetCost 0)
      (fun _ _=>Finset.sum_nonneg fun _ _=>HeatChannel.jet_nn ..) (Finset.mem_univ i))

end Model

end UV.OpticalMoment
