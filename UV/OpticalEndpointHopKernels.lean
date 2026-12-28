import UV.OpticalEndpointRemoval

/-! Integrating the two Green branches up to the carrier jump. No derivative of the moving radial trajectory is taken. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T:ℝ} {V:ℝ→ℂ}

def feed (m T:ℝ) (V:ℝ→ℂ) (i j:Bool) (t s r:ℝ) :=
  decay (rate m i) t r*(link V i r*green m T V (!i) j r s)

theorem decay_continuous (a t:ℝ) : Continuous (decay a t) :=
  continuous_iff_continuousAt.mpr fun r=>(decay_d a t r).continuousAt

theorem feed_left (m T:ℝ) (v:Continuous V) (i j:Bool) (s t:ℝ)
    {a b:ℝ} (h:a≤b) (e:b≤s) :
    IntervalIntegrable (feed m T V i j t s) volume a b ∧
    (∫ r in a..b,feed m T V i j t s r)=decay (rate m i) t b*past m T V i j b s-
      decay (rate m i) t a*past m T V i j a s := by
  let f:=fun r=>link V i r*past m T V (!i) j r s
  have c:Continuous f:=(link_ct v i).mul (past_ct m T v (!i) j s)
  have d : (fun r=>decay (rate m i) t r*f r) =ᶠ[ae (volume.restrict (uIoc a b))]
      feed m T V i j t s := by
    rw [uIoc_of_le h,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [feed,f,green,if_neg (not_le.mpr (hr.2.trans_le e))]
  exact ⟨(((decay_continuous _ _).mul c).intervalIntegrable a b).congr_ae d,
    (intervalIntegral.integral_congr_ae_restrict d.symm).trans
      (incoming_step (F:=fun r=>past m T V i j r s) (rate m i) a b t (past_d m T v i j s) c)⟩

theorem feed_right (m T:ℝ) (v:Continuous V) (i j:Bool) (s t:ℝ)
    {a b:ℝ} (h:a≤b) (e:s≤a) :
    IntervalIntegrable (feed m T V i j t s) volume a b ∧
    (∫ r in a..b,feed m T V i j t s r)=decay (rate m i) t b*future m T V i j b s-
      decay (rate m i) t a*future m T V i j a s := by
  let f:=fun r=>link V i r*future m T V (!i) j r s
  have c:Continuous f:=(link_ct v i).mul (future_ct m T v (!i) j s)
  have d : (fun r=>decay (rate m i) t r*f r) =ᶠ[ae (volume.restrict (uIoc a b))]
      feed m T V i j t s := by
    rw [uIoc_of_le h]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [feed,f,green,if_pos (e.trans hr.1.le)]
  exact ⟨(((decay_continuous _ _).mul c).intervalIntegrable a b).congr_ae d,
    (intervalIntegral.integral_congr_ae_restrict d.symm).trans
      (incoming_step (F:=fun r=>future m T V i j r s) (rate m i) a b t (future_d m T v i j s) c)⟩

theorem feed_jump (hm:0<m) (ht:0≤T) (v:Continuous V) (i j:Bool) (s t:ℝ)
    {a b:ℝ} (h:a≤s) (e:s≤b) :
    (∫ r in a..b,feed m T V i j t s r)=decay (rate m i) t b*future m T V i j b s-
      decay (rate m i) t a*past m T V i j a s-
        decay (rate m i) t s*(if i=j then 1 else 0) := by
  obtain ⟨l,u⟩:=feed_left m T v i j s t h le_rfl
  obtain ⟨r,w⟩:=feed_right m T v i j s t e le_rfl
  rw [←intervalIntegral.integral_add_adjacent_intervals l r,u,w,←jump hm v ht i j s]
  ring

end Flow

end UV.OpticalMoment
