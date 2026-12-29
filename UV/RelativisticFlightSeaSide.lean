import UV.RelativisticFlightSeaBound
import UV.RelativisticFlightSeaMatrix

/-! The two unmarked ribbons are the one-sided reference inverse times the heat matrix and its exact spin adjoint. The rate and the spatial symbol are evaluated at the same shifted lattice momentum. -/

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

def pairSide (i:Bool) (q:M.History) (k:Site):Entry (Fin d):=
  if i then (M.pairEntry D q k).dagger else M.pairEntry D q k
def sideKernel (i:Bool) (q:M.History) (k:Site):strip d:=
  (M.particle k).fullEdge (M.pairSide D i q k) i

theorem side_m (i:Bool):
    Measurable (fun z:(M.Shot n × SpinTime d) × SpinTime d=>
      (M.sideKernel D i z.1.1.1.1 z.1.1.2).val z.1.2 z.2):=by
  have b:Measurable (fun z:Site × ℝ × ℝ=>(M.particle z.1).directSlot i z.2.1 z.2.2):=
    measurable_from_prod_countable_right fun k=>
      (M.particle k).timeSlots.bareSlot_m i measurable_fst measurable_snd
  have f:Family (fun x:M.Shot n=>M.pairSide D i x.1.1 x.2):=by
    have r:=M.pair_family D (a:=fun x:M.Shot n=>x.1.1) (k:=fun x=>x.2)
      measurable_fst.fst measurable_snd
    cases i
    · exact r
    exact r.dagger
  exact (b.comp (measurable_fst.fst.snd.prodMk (measurable_fst.snd.fst.prodMk measurable_snd.fst))).mul
    (Measurable.comp f (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd.snd))))

theorem side_price (i:Bool) (q:M.History) (k:Site) (x y:SpinTime d) (b:y.1∈Ioc 0 M.T):
    ‖(M.sideKernel D i q k).val x y‖≤D.C*M.envelope (q.1.val y.1) (M.charged k):=by
  change ‖(M.particle k).directSlot i x.1 y.1*(M.pairSide D i q k).hop y.1 x.2 y.2‖≤_
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ((M.particle k).slot_one ..)).trans
  have c:=M.spin_cap D q k y.1
  rw [M.clip_self (Ioc_subset_Icc_self b)] at c
  cases i
  · exact c _ _
  change ‖conj _‖≤_
  rw [Complex.norm_conj];exact c _ _

def unmarkedSide (n:ℕ) (i:Bool):M.Ribbon n d where
  fee:=.fixed (D.C*√M.squareConstant) (mul_nonneg D.nn (sqrt_nonneg _))
  kernel z:=M.sideKernel D i z.1.1 z.2
  m:=M.side_m D i
  pay u h x y a s:=by
    obtain ⟨c,b⟩:=M.squared_envelope.choose_spec.2 _ (M.inside_point h.1 (Ioc_subset_Icc_self a)) M.bias
    rw [tollOf,M.amount_fixed,mul_pow,sq_sqrt M.squareConstant_nn,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ((c.sum_le_tsum s
      (fun _ _=>sq_nonneg _)).trans b) (sq_nonneg _))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.side_price D i _ k x y a) _

end Model

end UV.OpticalMoment
