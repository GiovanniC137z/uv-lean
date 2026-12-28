import UV.OpticalEndpointSplice

/-! The extra unsplit symbol and ordered inverse kernel actually belong to the graph constructors. This supplies a spatial sum for one-mark loops, including a whole contact on the marked hop. -/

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
variable {cal : Bool} (M : Model cal)

variable {Ω : Type} [MeasurableSpace Ω] {p : Ω→M.Path} {φ : Ω→ℝ→ℂ} {k : Ω→Site}
    {s t : Ω→ℝ} {X : Type} [MeasurableSpace X] {n : ℕ}

theorem leg_m (i : Bool) (m : Measurable (Function.uncurry φ))
    (a : Measurable s) (b : Measurable t) :
    Measurable (fun q=>M.leg (φ q) i (s q) (t q)) := by
  have t0 : Measurable (fun q=>φ q (t q)) := m.comp (measurable_id.prodMk b)
  have d (r : ℝ) : Measurable (fun q=>Flow.decay r (s q) (t q)) :=
    Complex.measurable_ofReal.comp (measurable_const.mul (a.sub b)).exp
  cases i
  · have e : MeasurableSet {q|t q∈M.gate false (s q)} :=
      (measurableSet_lt measurable_const b).inter (measurableSet_lt b a)
    exact ((d (-M.m)).mul t0).indicator e
  · have e : MeasurableSet {q|t q∈M.gate true (s q)} :=
      (measurableSet_lt a b).inter (measurableSet_lt b measurable_const)
    exact ((d M.m).mul (continuous_star.measurable.comp t0)).neg.indicator e

theorem bridge_mask (hp : Measurable p) (hk : Measurable k) (hs : Measurable s)
    (ht : Measurable t) (m : Measurable (Function.uncurry φ))
    (c : ∀ q, Continuous (φ q)) (u : ∀ q t,‖φ q t‖=1) (i : Bool) :
    ∃ H : M.Mask p,H.value = fun q=>M.bridge (p q) (φ q) (k q) i (M.clip (s q)) (t q) := by
  obtain ⟨J,h⟩:=M.flight_price p φ k (!i) (!i) t s hp hk ht hs m c u
  let F : M.Mask p := Mask.fixed p _ (M.leg_m i m (M.clip_m.comp hs) ht) zero_le_one
    (fun q=>M.leg_bound (u q) i _ _)
  refine ⟨F.mul J,?_⟩
  simp only [Mask.mul,h]
  rfl

def emptyEnds (n : ℕ) : Bundle n := ⟨[],fun _=>.space⟩

def extra (q : M.Point X ℝ n) : ℂ := M.onsite q.1.1 q.2.2 q.2.1

theorem extra_route : M.Route X n true [] [] M.slab M.extra := by
  obtain ⟨C,h,b⟩:=M.symbol_bound
  have z : Measurable (fun q : M.Point X ℝ n=>q.1.1.val q.2.1) :=
    M.eval_m (p:=fun q : M.Point X ℝ n=>q.1.1) (s:=fun q=>q.2.1)
      measurable_fst.fst measurable_snd.fst
  have k0 : Measurable (fun q : M.Point X ℝ n=>M.charged q.2.2) :=
    (measurable_of_countable M.charged).comp measurable_snd.snd
  have m : Measurable (M.extra (X:=X) (n:=n)) := by
    have c := M.symbol_cont.measurable.comp (z.prodMk k0)
    have mc := Complex.measurable_ofReal.comp c
    exact mc
  let H : M.Vertex X n := ⟨M.extra (X:=X) (n:=n),m,fun _=>M.bias,C,h,by
    intro q t ht k
    rw [extra,Complex.norm_real,Real.norm_eq_abs]
    exact b _ (q.1.property t ht) _⟩
  have e : M.unsplit (some H) (emptyEnds n) (emptyEnds n)=M.extra := by
    funext q
    simp [unsplit,localValue,H,tips,emptyEnds]
  rw [←e]
  exact Route.retained H (emptyEnds n) (emptyEnds n)

end Model

end UV.OpticalMoment
