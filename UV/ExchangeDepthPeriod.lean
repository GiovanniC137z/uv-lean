import UV.ExchangeDepthSpatialMass
import UV.ContinueTwoBandFourierRawCells
import UV.ContinueTwoBandFourierPolygonLifts

/-! Unfold all four independent cell lifts. The winding chosen on the closing displacement is a total winding, with no restriction on the other three. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_formula from UV.ExchangeDirectMass
open private UV.SectorPlane.product_bounds from UV.ContinueTwoBandFourierPolygonLifts
variable {L r : ℝ}

theorem heat_lattice (hk : 0<κ) (hL : 0<L) (hr : 0<r) (x : Spatial) :
    Summable (fun k => heat κ r (x+orderedHopLattice L k)) := by
  have a := (orderedHop_winding_summable (c:=(4*κ*r)⁻¹) (by positivity) hL (-x)).mul_left
    (((4*π*(κ*r))^(3/2:ℝ))⁻¹)
  apply a.congr
  intro k
  rw [heat,UV.ClosedReturn.density_formula (by positivity),orderedHopWindingGaussian,
    sub_neg_eq_add,add_comm _ x,neg_mul,div_eq_inv_mul _ (4*κ*r)]

abbrev QuadEdge := Fin 4→Spatial

def turn (z : QuadEdge) : QuadEdge := ![z 1,z 2,z 3,z 0]
def undo (u : Fin 4→ℝ) : Fin 4→ℝ := ![u 3,u 0,u 1,u 2]
def freeTurn (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :=
  turn (orderedHopSpatialIncrements (orderedHopLattice L w) z)
def envelope (κ : ℝ) (u : Fin 4→ℝ) (z : QuadEdge) := ∏ i,heat κ (u i) (z i)

theorem turn_cont : Continuous turn := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

theorem turn_prod (κ : ℝ) (u : Fin 4→ℝ) (z : QuadEdge) :
    envelope κ u (turn z)=envelope κ (undo u) z := by
  simp [envelope,turn,undo,Fin.prod_univ_four]
  ring

theorem lattice_entry (hk : 0<κ) (hL : 0<L) {u : Fin 4→ℝ} (hu : ∀ i,0<u i)
    {F : QuadEdge→ℂ} (bd : ∀ z,‖F z‖≤envelope κ u z) (v : QuadEdge) :
    Summable (fun k : Fin 4→OrderedHopWinding => F (turn (fun j => v j+orderedHopLattice L (k j)))) := by
  let b (j : Fin 4) (k : OrderedHopWinding) := heat κ (undo u j) (v j+orderedHopLattice L k)
  have p : ∀ j,0<undo u j := by
    intro j
    fin_cases j <;> simp [undo,hu]
  have hb := UV.SectorPlane.product_bounds b (fun j=>heat_lattice hk hL (p j) _) (fun _ _=>heat_nn ..)
  apply hb.of_norm_bounded
  intro k
  exact (bd _).trans_eq (turn_prod κ u _)

theorem free_coordinates (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    freeTurn L w z= ![z 0,z 1,z 2,orderedHopLattice L w - ∑ i,z i] := by
  funext i
  fin_cases i <;> rfl

theorem free_continuous (L : ℝ) (w : OrderedHopWinding) :
    Continuous (freeTurn L w) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [free_coordinates] <;> fun_prop

theorem free_size (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    ∑ i,freeTurn L w z i=orderedHopLattice L w := by
  simp [free_coordinates,Fin.sum_univ_four,Fin.sum_univ_three]
  abel

theorem free_edges (L : ℝ) (q : Cross T) :
    freeTurn L (wind q) (shape q)=step L q := by
  funext i
  fin_cases i <;> simp [free_coordinates,Fin.sum_univ_three,step,exchangeEdges]
  abel

end UV.BandExchange
