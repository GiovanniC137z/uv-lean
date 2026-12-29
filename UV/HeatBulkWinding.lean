import UV.HeatBulkLine
import UV.HeatBulkWrap

/-! The twist about a fixed root commutes with summation of all images, including the winding increments of the perturbed connection. -/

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


include ha hb h hp hn in
theorem wound (o z u y:V) (i j:Fin 4):
    let K:=fun (A:V→V)=>endpointSpin (frame hr) a e A (z+y) (u+y) (i,j)
    let p:=fun r=>pivot R e B.A o r y
    Charged μ (e^2) (cushion a M * ∑' w:Net (frame hr),liftSize (2*a) (path z u w))
      (cushion a M * toll B e o z u (2*a) y)
      (fun x _ s=>K (F x s).A)
      (fun x _ s=>Complex.exp (p z-p u)*K (G x s).A)
      (fun x _ s=>Complex.exp (-p z - -p u)*K (H x s).A):=by
  intro K p
  let W:=Net (frame hr)
  let f (A:V→V) (w:W):=liftedEntry a e A (z+y) (path z u w) i j
  let J (w:W):=e*link R B.A o z u (path z u w) y
  let k (w:W):=liftSize (2*a) (path z u w)
  have hf (A:V→V):HasSum (f A) (K A):=by
    simpa only [f,K,path,add_sub_add_right_eq_sub] using
      endpoint_entry_limit (frame hr) ha e A (z+y) (u+y) i j
  have hk:Summable k:=lift_sum _ (by positivity) (u-z)
  have hj:Summable (fun w=>k w*J w^2):=price_sum B e o z u hb (by positivity) y
  apply wrap (f:=fun w x _ s=>f (F x s).A w) (J:=J)
    (fun w=>lifted ha h e (z+y) (path z u w) i j) (hk.hasSum.mul_left _)
  · simpa only [mul_assoc] using hj.hasSum.mul_left (cushion a M)
  · exact fun x _ s=>hf (F x s).A
  · intro x _ s
    simp only [J,f,entry_plus (hp x s)]
    exact (hf (G x s).A).mul_left _
  · intro x _ s
    simp only [J,f,entry_minus (hn x s)]
    exact (hf (H x s).A).mul_left _

end Fluctuation
end UV.HeatBulk
