import UV.OpticalEndpointRotorMask
import UV.OpticalEndpointSecond

/-! One-mark cycles at the static twist. Exposing one unmarked hop produces the same shift in its inverse and spatial trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
variable (M : Model)

variable {Ω : Type} [MeasurableSpace Ω] {p : Ω→M.Path} {φ : Ω→ℝ→ℂ} {k : Ω→Site}
    {s t : Ω→ℝ} {X : Type} [MeasurableSpace X] {n : ℕ}

theorem moving_bridge {y : Ω→Spatial} (hy : Measurable y) (hp : Measurable p) (hk : Measurable k) (hs : Measurable s)
    (ht : Measurable t) (m : Measurable (Function.uncurry φ))
    (c : ∀ q, Continuous (φ q)) (u : ∀ q t,‖φ q t‖=1) (i : Bool) :
    ∃ H : M.Mask p,H.value = fun q=>(M.placed (y q)).bridge (p q) (φ q) (k q) i (M.clip (s q)) (t q) := by
  obtain ⟨J,h⟩:=M.varying_flight_price p hy φ k (!i) (!i) t s hp hk ht hs m c u
  let F : M.Mask p := Mask.fixed p _ (M.leg_m i m (M.clip_m.comp hs) ht) zero_le_one
    (fun q=>M.leg_bound (u q) i _ _)
  refine ⟨F.mul J,?_⟩
  simp only [Mask.mul,h]
  rfl

def extraTwist (y : M.Base X n→Spatial) (q : M.Point X ℝ n) : ℂ :=
  (M.placed (y q.1)).onsite q.1.1 q.2.2 q.2.1

theorem varying_extra {y : M.Base X n→Spatial} (hy : Measurable y) :
    M.Route X n true [] [] M.slab (M.extraTwist y) := by
  obtain ⟨C,h,b⟩:=M.symbol_bound
  have z : Measurable (fun q : M.Point X ℝ n=>q.1.1.val q.2.1) :=
    M.eval_m (p:=fun q : M.Point X ℝ n=>q.1.1) (s:=fun q=>q.2.1)
      measurable_fst.fst measurable_snd.fst
  have k0 : Measurable (fun q : M.Point X ℝ n=>M.momentum q.2.2+y q.1) :=
    ((measurable_of_countable M.momentum).comp measurable_snd.snd).add (hy.comp measurable_fst)
  have m : Measurable (M.extraTwist y) := by
    have c := M.symbol_cont.measurable.comp (z.prodMk k0)
    have mc := Complex.measurable_ofReal.comp c
    exact mc
  let H : M.Vertex X n := ⟨M.extraTwist y,m,y,C,h,by
    intro q t ht k
    rw [extraTwist,Complex.norm_real,Real.norm_eq_abs]
    exact b _ (q.1.property t ht) _⟩
  have e : M.unsplit (some H) (emptyEnds n) (emptyEnds n)=M.extraTwist y := by
    funext q
    simp [unsplit,localValue,H,tips,emptyEnds]
  rw [←e]
  exact Route.retained H (emptyEnds n) (emptyEnds n)

end Model

end UV.OpticalMoment
