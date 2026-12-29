import UV.RelativisticFlightSeaSide
import UV.RelativisticFlightSeaHS

/-! At zero electric charge every spatial mode has an actual two-sided inverse from the directed dissipative estimate. The polynomial majorant is uniform over all translated modes. The one-contact Schur blocks have both required negative signs. -/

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

def seaMass (p:M.Path):=M.seaRate D*M.B p
def seaCap (p:M.Path):=1+√(M.slab.real univ*M.seaMass D p)
def seaMax (p:M.Path):=1+M.seaCap D p*(1+M.seaMass D p*M.m⁻¹)*M.seaCap D p
theorem sea_paid:M.Affordable (M.seaMax D):=by
  have a:=(M.fixed_afford (M.sea_nn D)).mul M.B_afford
  have c:=M.fixed_afford zero_le_one
  have t:=c.add (((M.fixed_afford (show 0≤M.slab.real univ from measureReal_nonneg)).mul a).root)
  exact c.add ((t.mul (c.add (a.mul (M.fixed_afford (inv_nonneg.mpr M.hm.le))))).mul t)

def inverseFee (n:ℕ):M.Ticket n:=.scale _ (M.sea_paid D)
def seaBlock (i j:Bool) (q:M.History) (k:Site):M.scene d:=
  (M.particle k).invBlock (M.pairEntry D q k) (spinCount d) (M.filmBasis d) i j
theorem seaBlock_m (i j:Bool):Action (fun z:M.History × Site=>M.seaBlock D i j z.1 z.2):=by
  intro x
  apply from_coordinates (M.filmBasis d)
  intro l
  apply measurable_from_prod_countable_left
  intro k
  have a:Action (fun q=>M.seaBlock D i j q k):=
    (M.particle k).family_block (spinCount d) (M.filmBasis d)
      (M.pair_family D (k:=fun _=>k) measurable_id measurable_const) i j
  exact (stronglyMeasurable_const.inner (a x)).measurable

theorem seaBlock_cost (i j:Bool) (q:M.History) (h:M.inside q.1) (k:Site):
    ‖M.seaBlock D i j q k‖≤M.seaMax D q.1:=by
  refine ((M.particle k).block_bound (M.pairEntry D q k) (spinCount d) (M.filmBasis d) i j).trans ?_
  have c:(M.particle k).chargeCost (M.pairEntry D q k) (spinCount d)≤M.seaMass D q.1:=
    M.band_le D q h k
  have b:=((M.particle k).chargeCost_nn (M.pairEntry D q k) (spinCount d))
  have p:=b.trans c
  have a:=M.particle_ge k
  have g:=M.hm
  have y:=(M.particle k).hm
  have e:(M.particle k).slab=M.slab:=rfl
  unfold blockRate capRate costRate seaMax seaCap
  rw [div_eq_mul_inv,e]
  gcongr

theorem single_contact (p:M.Shot n) (U V:M.scene d):
    let W:=M.seaBlock D false false p.1.1 p.2
    let X:=(M.unmarkedSide D n false).raw p
    let Y:=(M.unmarkedSide D n true).raw p
    M.seaBlock D false true p.1.1 p.2*V= -(W*X*V) ∧
    M.seaBlock D true false p.1.1 p.2*U= -(Y*(W*U)):=by
  exact ⟨neg_mul _ _,by simp only [seaBlock,invBlock,neg_mul,mul_assoc];rfl⟩

end Model

end UV.OpticalMoment
