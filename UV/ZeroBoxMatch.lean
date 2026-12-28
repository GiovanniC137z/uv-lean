import UV.ZeroBoxSegment
import UV.ZeroBoxUnfold

/-! The fraction integral of a routed affine vertex is the original straight Wilson multiplier, both on the spatial continuum and on a reciprocal lattice after the lift sum. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
local notation "Args" => S × (L → V)

open scoped Matrix.Norms.L2Operator SchwartzMap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable (p : PathData S L) {k : ℕ} (l : Fin k → L)
  (f : 𝓢(Spatial,Matrix ι ι ℂ)) (u : Fin k → UnitVector Spatial)

omit [DecidableEq L] in
theorem frozen_hop (s : S) (q : L → V) (y : Spatial) :
    (p.hop u).value (ι:=ι) f (s,q) y = jet (ι:=ι) f u (y+point (p.vec (s,q))) := by
  simp [RootWilsonRoute.value,PathData.hop,gradedWilsonMark,jet]

theorem fraction_hop (s : S) (q : L → V) (y : Spatial) :
    (∫ t,((markedPath p l).hop u).value (ι:=ι) f ((s,t),q) y ∂twoBandPathFractions k) =
      gradedWilsonMark f u (point (p.vec (s,q))) (fun j => point (q (l j))) y := by
  apply integral_congr_ae
  filter_upwards [fraction_ae k] with t ht
  rw [frozen_hop,marked_point]
  simp only [ht,jet]

theorem reciprocal_hop {d : ℝ} (hd : 0<d) (s : S) (q : L → V) (y : Spatial)
    (hy : Grid d y) (hp : Grid d (point (p.vec (s,q)))) :
    HasSum (fun j : Mode => ∫ z : Spatial,
        (twoBandDisplacementWave (y+point (p.vec (s,q))) z *
          twoBandLinkVariations (List.ofFn (fun i =>
            twoBandLineMode (u i) (point (q (l i))) (z+node (period d) j))) 0) •
          gradedDisplacementKernel f (z+node (period d) j) ∂tileMass (period d))
      (∫ t,((markedPath p l).hop u).value (ι:=ι) f ((s,t),q) y ∂twoBandPathFractions k) := by
  rw [fraction_hop]
  exact periodized_contact hd f u (point (p.vec (s,q))) (fun j => point (q (l j))) (k:=y) (hy.add hp)

end UV.BoxLimit