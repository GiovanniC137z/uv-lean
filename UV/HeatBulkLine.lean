import UV.HeatBulkMoments

/-! The actual oriented Wilson line uses the two opposite backgrounds throughout. Its integrable majorant is quadratic in the line integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop UV.BoundedHop
variable {R a M:ℝ} {hr:0<R}
variable {F:Ω→Sign→Connection (frame hr)} {B:Connection (frame hr)}
  {G H:Ω→Sign→Connection (frame hr)} (ha:0<a) (hb:Spaced (frame hr))
  (h:Clocks μ M F) (e:ℝ)


include h ha in
theorem lifted (z v:V) (i j:Fin 4):
    Pulse μ (e^2) (cushion a M * liftSize (2*a) v)
      (fun x _ s=>liftedEntry a e (F x s).A z v i j):=by
  obtain ⟨u,w⟩:=lift_room ha h.nn v
  have n:=lift_nn a v
  refine ⟨n.trans u,fun x=>line (F x up).A z v^2*liftSize a v,
    fun _=>mul_nonneg (sq_nonneg _) n,((h.measurable z v).pow_const 2).mul_const _,
    (h.int z v).mul_const _,?_,Eventually.of_forall fun x _=>?_⟩
  · rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (h.bound z v) n).trans w
  have k:=lift_entry_le ha e (F x up).A z v i j
  rw [liftedEntry,norm_mul,chordPhase_norm,one_mul] at k
  change Bound _ _ (fun s=>unit (e*line (F x s).A z v)*spinKernel a v i j)
  rw [show (fun s=>unit (e*line (F x s).A z v)*spinKernel a v i j)=
    (fun s=>unit (e*wiggle (line (F x up).A z v) s)*spinKernel a v i j) from
      funext fun s=>by rw [h.signed x s]]
  exact (phase_steps e (line (F x up).A z v) k).grow u le_rfl

end Fluctuation
end UV.HeatBulk
