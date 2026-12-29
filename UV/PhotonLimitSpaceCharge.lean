import UV.PhotonLimitSpaceSlide

/-! Origin invariance at the level of each signed lifted polygon. Winding terms are reindexed even when an individual vertex crosses a cell boundary. -/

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

theorem move_eq (R:ℝ) (x:Step):move R y x=x+(0,y)+lifts R (turn R y x):=by
  rw [lift_coe,turn,Equiv.apply_symm_apply]
  exact Prod.ext (by simp [move]) rfl

theorem cycle_eq (R:ℝ) (P:Polygon n):
    stepsOf R (slide R y P)=stepsOf R P:=by
  ext1 j
  simp only [stepsOf,cycle,slide,Function.comp_apply,move_eq,Pi.add_apply,extra,map_add,map_sub]
  abel

structure Shift (B E:Background R) (y:Spatial):Prop where
  f:∀ t x,E.field (t,x)=B.field (t,x+y)
  s:∀ t x,E.scalarPart (t,x)=B.scalarPart (t,x+y)

variable {B E:Background R}
theorem Shift.root (h:Shift B E y) (z:Step) (v:Spatial) (t:ℝ):
    B.field (t,(move R y z).2+v)=E.field (t,z.2+v) ∧
    B.scalarPart (t,(move R y z).2+v)=E.scalarPart (t,z.2+v):=by
  have e:(move R y z).2+v=z.2+v+y+wind R (winding (turn R y z)):=by
    rw [move_eq,lift_coe,Prod.snd_add,Prod.snd_add]
    dsimp only
    abel
  rw [e,h.f,h.s,B.pf,B.ps]
  exact ⟨rfl,rfl⟩

theorem Shift.evaluate (h:Shift B E y) (D:Walk n) (z:Step):
    current B D (move R y z)=current E D z:=by
  have f (v:Spatial) (t:ℝ):=(h.root y z v t).1
  have s (v:Spatial) (t:ℝ):=(h.root y z v t).2
  simp only [current,action,vertical,across,f,s,show (move R y z).1=z.1 from rfl]

theorem Shift.charge (h:Shift B E y) (P:Polygon (n+1)):
    Vacuum.charge B (slide R y P)=Vacuum.charge E P:=by
  have e:=cycle_eq y R P
  unfold stepsOf at e
  rw [Vacuum.charge,Vacuum.charge,←actual_current,←actual_current,e]
  exact h.evaluate y _ _

end Space
end UV.PhotonLimit
