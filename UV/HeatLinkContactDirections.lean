import UV.HeatLinkContactList

/-! Successive variations of a field-valued function along arbitrary smooth real directions. The order list labels repeats separately. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem at_zero (F B : Connection b) : shift F B 0 = F := by
  cases F with
  | mk f h p =>
    cases f with
    | mk A a M m h =>
      simp [shift,dilation]

def diff (f : Connection b → E) (B : Connection b) (F : Connection b) :=
  deriv (fun t => f (shift F B t)) 0

def mixed (f : Connection b → E) (S : List (Connection b)) :=
  S.foldl diff f

def Along (f : Connection b → E) (B : Connection b) :=
  ∀ F t, HasDerivAt (fun s => f (shift F B s)) (diff f B (shift F B t)) t

theorem identifies {f g : Connection b → E} {B : Connection b}
    (h : ∀ F t, HasDerivAt (fun s => f (shift F B s)) (g (shift F B t)) t) :
    diff f B = g ∧ Along f B := by
  have r : diff f B = g := funext fun F => (h F 0).deriv.trans (congrArg g (at_zero F B))
  exact ⟨r,fun F t => by rw [r];exact h F t⟩

theorem mixed_cons (f : Connection b → E) (S : List (Connection b)) (B : Connection b) :
    mixed f (B::S) = mixed (diff f B) S := rfl

theorem along_zero {f : Connection b → E} {B : Connection b} (h : Along f B) (F : Connection b) :
    HasDerivAt (fun s => f (shift F B s)) (diff f B F) 0 := by
  simpa only [at_zero] using h F 0


end UV.SlabPhoton.Contact
