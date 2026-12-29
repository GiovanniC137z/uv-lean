import UV.PhotonLimitAerial

/-! Translation of every slab vertex, followed by reduction in the physical cell. The compensating integer shift of every winding preserves the joint integration measure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

open private index_measurable from UV.ContinueTwoBandFourierVertexCell

def move (R:ℝ) (y:Spatial) (x:Step):Step:=
  (x.1,twoBandCellReduce (side R) (side R) (side R) (x.2+y))

def turn (R:ℝ) (y:Spatial) (x:Step):Wind:=
  winding.symm (-(twoBandCellIndex (side R) (side R) (side R) (x.2+y)))

def extra (R:ℝ) (y:Spatial) (v:Walk n) (i:Fin n):Wind:=
  turn R y (v i)-turn R y (v (finRotate _ i))

def slide (R:ℝ) (y:Spatial) (P:Polygon n):Polygon n:=
  (P.1+extra R y P.2,move R y ∘ P.2)

theorem turn_m (R:ℝ):Measurable (turn R y):=
  (measurable_of_countable winding.symm).comp
    (((index_measurable ..).comp (measurable_snd.add measurable_const)).neg)

theorem extra_m (R:ℝ):Measurable (extra (n:=n) R y):=
  measurable_pi_lambda _ fun i=>((turn_m y R).comp (measurable_pi_apply i)).sub
    ((turn_m y R).comp (measurable_pi_apply (finRotate _ i)))

include hr
theorem move_law (L:ℝ):MeasurePreserving (move R y) (Vacuum.slab L R) (Vacuum.slab L R):=by
  rw [slab_prod]
  have h:MeasurePreserving (fun x=>twoBandCellReduce (side R) (side R) (side R) (x+y))
      (box R) (box R):=by
    simpa only [sub_neg_eq_add] using twoBand_cell_origin_preserving (side_pos hr)
      (side_pos hr) (side_pos hr) (-y)
  exact (MeasurePreserving.id _).prod h

theorem slide_law (L:ℝ):MeasurePreserving (slide (n:=n) R y) (polygons L R n)
    (polygons L R n):=by
  have h:MeasurePreserving (fun v:Walk n=>move R y ∘ v) (law L R n) (law L R n):=
    measurePreserving_pi (fun _=>Vacuum.slab L R) (fun _=>Vacuum.slab L R)
      (f:=fun _=>move R y) (fun _=>move_law hr y L)
  have a:MeasurePreserving (fun p:Walk n × (Fin n→Wind)=>(move R y ∘ p.1,p.2+extra R y p.1))
      ((law L R n).prod Measure.count) ((law L R n).prod Measure.count):=
    h.skew_product (g:=fun v w=>w+extra R y v)
      (measurable_snd.add ((extra_m y R).comp measurable_fst))
      (ae_of_all _ fun v=>(measurePreserving_add_right Measure.count (extra R y v)).map_eq)
  exact Measure.measurePreserving_swap.comp (a.comp Measure.measurePreserving_swap)

end Space
end UV.PhotonLimit
