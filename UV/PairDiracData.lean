import UV.PairDiracSource
import UV.PairDiracTransverse

/-! One label per incidence, including two different labels on a
self-loop. An internal line supplies opposite transfers with
unit directions. At an external soft limit the direction is
held fixed and the length alone tends to zero. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X : Type}
abbrev Leg (E X : Type) := X ⊕ E × Bool

def orient (k : OSFourSpace) (s : Bool) := if s then -k else k

theorem orient_norm (k : OSFourSpace) (s : Bool) : ‖orient k s‖=‖k‖ := by
  cases s <;> simp [orient]

theorem orient_cont (s : Bool) : Continuous (fun k => orient k s) := by
  cases s <;> simp [orient] <;> fun_prop

def sockets (a b : E → Direction) (x : Data X) (q : E → OSFourSpace) : Data (Leg E X) :=
  (Sum.elim x.1 (fun e => if e.2 then b e.1 else a e.1),
    Sum.elim x.2.1 (fun e => normal (orient (q e.1) e.2)),
    Sum.elim x.2.2 (fun e => ‖q e.1‖))

theorem socket_external (a b : E → Direction) (x : Data X) (q : E → OSFourSpace)
    (l : X) : transfers (sockets a b x q) (.inl l)=transfers x l := rfl

theorem socket_internal (a b : E → Direction) (x : Data X) (q : E → OSFourSpace)
    (e : E) (s : Bool) :
    transfers (sockets a b x q) (.inr (e,s))=orient (q e) s := by
  change ‖q e‖ • (normal (orient (q e) s)).val=_
  simpa only [orient_norm] using restore (orient (q e) s)

theorem sockets_meas (a b : E → Direction) (x : Data X) :
    Measurable (sockets a b x) := by
  refine measurable_const.prodMk (Measurable.prodMk ?_ ?_)
  · apply measurable_pi_lambda
    rintro (l|⟨e,s⟩)
    · exact measurable_const
    · exact normal_meas.comp ((orient_cont s).measurable.comp (measurable_pi_apply e))
  · apply measurable_pi_lambda
    rintro (l|⟨e,s⟩)
    · exact measurable_const
    · exact (measurable_pi_apply e).norm

theorem sockets_continuousAt {Z : Type} [TopologicalSpace Z] {y : Z}
    (a b : E → Direction) {x : Z → Data X} (hx : ContinuousAt x y)
    {q : Z → E → OSFourSpace} (hq : ContinuousAt q y) (hn : ∀ e,q y e ≠0) :
    ContinuousAt (fun r => sockets a b (x r) (q r)) y := by
  refine ContinuousAt.prodMk (continuousAt_pi.mpr ?_)
    ((continuousAt_pi.mpr ?_).prodMk (continuousAt_pi.mpr ?_))
  · rintro (l|⟨e,s⟩)
    · exact (continuousAt_pi.mp hx.fst l)
    · exact continuousAt_const
  · rintro (l|⟨e,s⟩)
    · exact continuousAt_pi.mp hx.snd.fst l
    · have h : orient (q y e) s ≠ 0 := by
        cases s <;> simp [orient,hn e]
      exact (normal_cont h).comp (f:=fun r => orient (q r e) s)
        ((orient_cont s).continuousAt.comp (f:=fun r => q r e) (continuousAt_pi.mp hq e))
  rintro (l|⟨e,s⟩)
  · exact continuousAt_pi.mp hx.snd.snd l
  · exact (continuousAt_pi.mp hq e).norm

theorem sockets_soft (a b : E → Direction) {x : ℝ → Data X} (hx : ContinuousAt x 0)
    {q : ℝ → E → OSFourSpace} (hq : ContinuousAt q 0) (hn : ∀ e,q 0 e ≠0) :
    ContinuousAt (fun r => sockets a b (x r) (q r)) 0 :=
  sockets_continuousAt (y:=0) a b hx hq hn

end UV.PairPlane.Diagonal
