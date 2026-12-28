import UV.OpticalEndpointHopJoint
import UV.OpticalEndpointHopAllTimes

/-! Explicit generators for the edge and the test masks used in the incidence rules. This includes open strings of length zero and freely varying spatial momentum translations. -/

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
open Hopping
variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {k:Ω→Site}
    {φ:Ω→ℝ→ℂ} {t s:Ω→ℝ} {z:Ω→Tape}

def stretch (hb:M.E.b=0) (hp:Measurable p) (hk:Measurable k)
    (m:Measurable (Function.uncurry φ)) (u:∀ x r,‖φ x r‖=1)
    (i j:Bool) (ht:Measurable t) (hs:Measurable s) (hz:Measurable z) : M.Mask p :=
  Mask.fixed p (fun x=>M.paidHops (M.field (p x) (φ x) (k x)) i j (t x) (s x) (z x))
    (M.paid_m (M.field_m hp hk m) i j ht hs hz) zero_le_one
    (fun x=>M.paid_unit (M.scalar_price hb _ _ (u x)) _ _ _ _ _)

theorem stretch_exact (hb:M.E.b=0) (hp:Measurable p) (hk:Measurable k)
    (m:Measurable (Function.uncurry φ)) (u:∀ x r,‖φ x r‖=1)
    (i j:Bool) (ht:Measurable t) (hs:Measurable s) (hz:Measurable z) (x:Ω) :
    (M.tapeCost (z x):ℂ)*(M.stretch hb hp hk m u i j ht hs hz).value x=
      M.hops (M.field (p x) (φ x) (k x)) i j (t x) (s x) (z x) :=
  M.paid_exact (M.scalar_price hb _ _ (u x)) i j _ _ _

theorem time_packet (p:Ω→M.Path) (ht:Measurable t) {v:ℝ→ℂ}
    (hv:ContinuousOn v (Icc 0 M.T)) :
    ∃ H:M.Mask p,∀ x,H.value x=v (M.clip (t x)) := by
  obtain ⟨C,c⟩:=isCompact_Icc.exists_bound_of_continuousOn hv
  have a:0≤C:=(norm_nonneg _).trans (c _ (M.clip_in 0))
  have b:Continuous (v ∘ M.clip):=hv.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) M.clip_in
  exact ⟨Mask.fixed p (fun x=>v (M.clip (t x))) (b.measurable.comp ht) a
    (fun x=>c _ (M.clip_in _)),fun _=>rfl⟩

theorem recover_stretches {d:ℕ} (z:Fin d→Tape) (V:Fin d→ℝ→ℂ)
    (h:∀ i r,‖V i r‖≤|M.g|) (i j:Fin d→Bool) (t s:Fin d→ℝ) :
    (M.timeBill z:ℂ)*(∏ k,M.paidHops (V k) (i k) (j k) (t k) (s k) (z k))=
      ∏ k,M.hops (V k) (i k) (j k) (t k) (s k) (z k) := by
  rw [timeBill,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _=>M.paid_exact (h k) _ _ _ _ _

end Model

end UV.OpticalMoment
