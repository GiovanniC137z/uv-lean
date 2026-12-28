import UV.OpticalEndpointShiftIdentify

/-! Finite angular words of variable length. The lengths, signs, and times may depend measurably on every loop, including all of the cut times. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


abbrev Moves := ℕ × (ℕ→ℤ) × (ℕ→ℝ)
def increments (u:Moves) (i:Fin u.1) := u.2.1 i.val
def jumpTimes (u:Moves) (i:Fin u.1) := M.clip (u.2.2 i.val)

def historyWeight (D:BundleGap) (k:D.Sector) (p:M.Path) (u:Moves) :=
  M.wordFactor p D k (increments u) (M.jumpTimes u)

theorem history_bound (D:BundleGap) (k:D.Sector) (p:M.Path) (u:Moves) :
    |M.historyWeight D k p u|≤1 := by
  have e:=(M.word_range p D k (increments u) (M.jumpTimes u)).2
  exact (abs_of_pos e.1).trans_le e.2

theorem history_realized (D:BundleGap) (k:D.Sector) (p:M.Path) (u:Moves) (θ:Theta) :
    (∫ z,M.winding (D.freq k.val) (M.plant p z θ)*
        ∏ i,M.shift (D.jump*increments u i) (M.plant p z θ) (M.jumpTimes u i) ∂noise)=
    fourier (D.jump*∑ i,increments u i) θ*(M.penalty D p*M.historyWeight D k p u:ℝ) :=
  M.bundle_word p θ D k _ _ (fun _=>M.clip_in _)

theorem history_m {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path}
    (D:BundleGap) (k:D.Sector) {u:Ω→Moves} (m:Measurable p) (h:Measurable u) :
    Measurable (fun x=>M.historyWeight D k (p x) (u x)) := by
  let F (d:ℕ) (q:Ω × ℝ):ℤ:=∑ i:Fin d,
    if M.clip ((u q.1).2.2 i.val)≤q.2 then (u q.1).2.1 i.val else 0
  have a (d:ℕ):Measurable (F d) := Finset.measurable_sum _ fun i _=>
    Measurable.ite (measurableSet_le (M.clip_m.comp ((measurable_pi_apply i.val).comp
      (h.snd.snd.comp measurable_fst))) measurable_snd)
      ((measurable_pi_apply i.val).comp (h.snd.fst.comp measurable_fst)) measurable_const
  have b:Measurable (fun q:Ω × ℝ=>F (u q.1).1 q) :=
    (measurable_from_prod_countable_right (f:=Function.uncurry F) a).comp
      ((h.fst.comp measurable_fst).prodMk measurable_id)
  have v:Measurable (fun q:Ω × ℝ=>(F (u q.1).1 q:ℝ)) :=
    (measurable_of_countable (fun n:ℤ=>(n:ℝ))).comp b
  have g:Measurable (fun q:Ω × ℝ=>(p q.1).val q.2) := M.eval_m (m.comp measurable_fst) measurable_snd
  have c:=((((v.const_mul (D.jump:ℝ)).const_add (D.freq k.val)).pow_const (2:ℕ)).sub_const
    (D.lower^2)).mul ((g.pow_const (8:ℕ)).inv)
  exact ((c.stronglyMeasurable.integral_prod_right' (ν:=M.slab)).measurable.neg).exp

end Model

end UV.OpticalMoment
