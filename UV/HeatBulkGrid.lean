import UV.HeatBulkWinding
import UV.HeatBulkPack
import UV.HeatBulkEnlarge

/-! On each cubature of the four-plane cell, the same gauge about a root acts on all three background values and all radial parameters. -/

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
  (hp:∀ x s z,(G x s).A z=(F x s).A z+B.A z)
  (hn:∀ x s z,(H x s).A z=(F x s).A z-B.A z)
variable {I:Type} {ε m n:ℝ} (P:Partition (frame hr) ε I)
    (hm:0<m) (hg:0<n) (he:n=m/cushion a M)


def grid (P:Partition (frame hr) ε I) (a m e:ℝ) (y:V)
    (F:Ω→Sign→Connection (frame hr)):Family Ω (I × Fin 4):=
  fun x s=>model P y e (F x s).A a m
def axis (P:Partition (frame hr) ε I) (e:ℝ) (B:Connection (frame hr))
    (y:V) (o i:I × Fin 4):=pivot R e B.A (P.pt o.1) (P.pt i.1) y

include h ha hb hm hg he hp hn in
theorem grid_charged (y:V) (o i j:I × Fin 4):
    let p:=axis P e B y o
    Charged μ (e^2) (bare (chooseRates (2*a) hg) (mesh P) i j) (fees P B (2*a) n e o y i j)
      (fun x _ s=>grid P a m e y F x s i j)
      (fun x _ s=>twist p (grid P a m e y G x s) i j)
      (fun x _ s=>twist (-p) (grid P a m e y H x s) i j):=by
  intro p
  have t:=(wound ha hb h e hp hn (P.pt o.1) (P.pt i.1) (P.pt j.1) y i.2 j.2).scale
    (factor_pos P hm i j) (ceiling_entry P ha hg hb he i j)
  simp only [grid,twist_apply,Pi.neg_apply,model_entry P y e (F _ _),model_entry P y e (G _ _),
    model_entry P y e (H _ _)]
  simpa only [p,axis,fees,Matrix.of_apply,sample,mul_left_comm (factor P m i j:ℂ),
    ←mul_assoc (factor P m i j),cost_eq P he] using t

end Fluctuation
end UV.HeatBulk
