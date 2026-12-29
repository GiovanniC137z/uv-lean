import UV.RelativisticFlightTowerHS

/-! Internal and spatial sums at a common external momentum. Arbitrary measurable translations preserve the bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)

def invoice (P:Fee n) (a:ℝ) (z:Modes Photon n):=ENNReal.ofReal (P.due M a z)
theorem invoice_join (P Q:Fee n) (a:ℝ) (z:Modes Photon n):
    invoice M (P.join Q) a z=invoice M P a z*invoice M Q a z:=by
  rw [invoice,Fee.combine,ENNReal.ofReal_mul (Fee.paid ..)];rfl

structure SceneEdge (P:Fee n) (L:Shot n→Op M D):Prop where
  m:Action L
  hs:∀ u a,0<a→a≤P.gain→∃ f:Site→ℝ≥0∞,summed f (invoice M P a u) ∧
    ∀ k,HS (D.film M) (L (u,k)) (f k)

structure SceneTip (P:Fee n) (x:Shot n→D.Film M):Prop where
  m:StronglyMeasurable x
  mass:∀ u a,0<a→a≤P.gain→summed (fun k=>‖x (u,k)‖ₑ) (invoice M P a u)

def route (y:Modes Photon n→Site) (p:Shot n):Shot n:=(p.1,p.2+y p.1)
theorem route_m {y:Modes Photon n→Site} (m:Measurable y):Measurable (route y):=
  measurable_fst.prodMk (measurable_snd.add (m.comp measurable_fst))

variable {P:Fee n} {L:Shot n→Op M D} {y:Modes Photon n→Site} {x:Shot n→D.Film M}
theorem edge_shift (a:SceneEdge M D P L) (m:Measurable y):
    SceneEdge M D P (fun p=>L (route y p)):=by
  refine ⟨a.m.compose (route_m m),fun u a' h y'=>?_⟩
  obtain ⟨f,b,c⟩:=a.hs u a' h y'
  refine ⟨fun k=>f (k+y u),?_,fun k=>c _⟩
  exact ((Equiv.addRight (y u)).tsum_eq (fun k=>f k^2)).le.trans b

theorem tip_shift (a:SceneTip M D P x) (m:Measurable y):
    SceneTip M D P (fun p=>x (route y p)):=by
  refine ⟨a.m.comp_measurable (route_m m),fun u a' h y'=>?_⟩
  exact ((Equiv.addRight (y u)).tsum_eq (fun k=>‖x (u,k)‖ₑ^2)).le.trans (a.mass u a' h y')

theorem ribbon_edge (A:Ribbon M n):SceneEdge M D (A.totalFee D) (A.raw D):=
  ⟨A.raw_m D,fun u _ h w=>⟨_,A.cost_summed D u h w,fun _=>A.raw_hs D _⟩⟩

end Visits
end Tower
end Model
end UV.OpticalMoment
