import UV.OpticalEndpointHopGeometric

/-! A countable disjoint union of finite strings of hop times. Padding does not integrate any extra time variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

abbrev Tape := ℕ × (ℕ→ℝ)

def encode (n:ℕ) (x:Fin n→ℝ) : Tape := (n,fun i=>if h:i<n then x ⟨i,h⟩ else 0)

def timesAt (n:ℕ) (x:ℕ→ℝ) (i:Fin n) := x i.val

theorem encode_m (n:ℕ) : Measurable (encode n) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro i
  by_cases h:i<n
  · simpa only [dif_pos h] using (measurable_pi_apply (X:=fun _:Fin n=>ℝ) ⟨i,h⟩)
  · simp only [dif_neg h]
    exact measurable_const

theorem recover (n:ℕ) (x:Fin n→ℝ) : timesAt n (encode n x).2=x := by
  funext i
  simp [timesAt,encode,i.isLt]

theorem timesAt_m (n:ℕ) : Measurable (timesAt n) :=
  measurable_pi_lambda _ fun i=>measurable_pi_apply i.val

theorem by_length {Ω Y:Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {x:Ω→Tape} (a:Measurable x) {f:(n:ℕ)→(Fin n→ℝ)→Ω→Y}
    (b:∀ n,Measurable (Function.uncurry (f n))) :
    Measurable (fun z=>f (x z).1 (timesAt (x z).1 (x z).2) z) := by
  have h : Measurable (fun w:ℕ × Ω=>f w.1 (timesAt w.1 (x w.2).2) w.2) :=
    measurable_from_prod_countable_right fun n=>
      (b n).comp (((timesAt_m n).comp a.snd).prodMk measurable_id)
  exact h.comp (a.fst.prodMk measurable_id)

end Hopping

end UV.OpticalMoment
