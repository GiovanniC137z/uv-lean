import UV.RelativisticFlightSeaResult
import UV.OpticalEndpointArbitraryJets

/-! The regularized single-contact variation is itself an absolute two-kernel carrier integral with the determinant sign. Successive nuclear variations at the same reference have no small-hopping hypothesis. -/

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
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:M.Ticket n}
variable {w:Waves X (M.film d)}
    {U G L:M.Shot n→M.scene d} {F:M.Shot n→M.film d→M.film d→Y→ℂ}
variable (D:PairSpecies d)

variable (p:M.Shot n) (A B:M.Ribbon n d)
def pairMark:Terms (M.film d):=Terms.fold (M.filmBasis d) (A.raw p) (B.raw p)
  (operator_square_columns _ _ _) (operator_square_columns _ _ _)

def markIntegral (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ]:=
  ∫ z,Magnetic.close w (M.seaBlock D false false p.1.1 p.2*A.raw p)
    (B.raw p) (fun x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫) z ∂μ.prod μ

theorem live_pair:(M.bandTerms D p.1.1 p.2).live:=
  (M.particle p.2).off_live (M.pairEntry D p.1.1 p.2) (spinCount d) (M.filmBasis d)

theorem mark_trace (t:w.tight μ):
    ((M.pairMark p A B).left (M.bandTerms D p.1.1 p.2).res).tr=M.markIntegral D p A B w μ:=by
  let W:=M.seaBlock D false false p.1.1 p.2
  have g:Chain w μ (M.filmBasis d) μ 1 (fun x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫) 1:=.gap
  have v:=(g.close_value t ((A.raw_hs p).left _ W) (B.raw_hs p)
    (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).2
  rw [one_mul] at v
  exact v.symm

theorem mark_response (t:w.tight μ):
    let C:=M.bandTerms D p.1.1 p.2
    HasDerivAt (fun z:ℂ=>(C.plus ((M.pairMark p A B).scaled z)).det)
      (C.det*(-M.markIntegral D p A B w μ)) 0:=by
  dsimp only
  rw [←M.mark_trace D p A B t]
  exact Terms.response _ _ _ (Terms.right _ (M.live_pair D p))

theorem successive (l:List (Terms (M.film d))):
    ∃ f,Terms.Expr f ∧ Terms.Iterated l Terms.det f:=
  Terms.Expr.iterate .det l

end Model

end UV.OpticalMoment
