import UV.ParityAnalyticShield

/-! A once-anchored Cauchy transform of the signed phase.
Its complex derivative follows from the exact difference quotient
and an integrable majorant uniform in a neighborhood. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def transform (b : ℝ → ℝ) (x z : ℂ) := ∫ v in Ioi (0:ℝ),resolvent b z x v
def coupled (b : ℝ → ℝ) (z w : ℂ) := ∫ v in Ioi (0:ℝ),pair b z w v

variable {b : ℝ → ℝ} {M D E J : ℝ} {z w x : ℂ}
  (hb : Measurable b) (hM : ∀ v,|b v|≤M)

theorem transform_pair (b : ℝ → ℝ) (hz : Guard z D) (hw : Guard w E) :
    transform b w z=(w-z)*coupled b z w := by
  rw [transform,coupled,←integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hv => resolvent_pair b hz hw hv)

include hb hM

theorem coupled_cont (hz : Guard z D) (hw : Guard w E) :
    ContinuousAt (fun u => coupled b u w) z := by
  refine tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun u => pair b u w) (f:=pair b z w)
    (fun v => cauchy v*(M*((2*D)*E))) ?_ ?_ (cauchy_int.mul_const _).integrableOn ?_
  · exact hz.near.mono fun _ h => (pair_int hb hM h hw).aestronglyMeasurable
  · exact hz.near.mono fun _ h => (ae_restrict_mem measurableSet_Ioi).mono
      fun _ hv => pair_bound hM h hw hv
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact (show ContinuousAt (fun u => pair b u w v) z by
    have h := hz.nonzero hv
    unfold pair
    fun_prop (disch:=assumption))

theorem transform_inc (hx : Guard x J) (hz : Guard z D) (hw : Guard w E) :
    transform b x w-transform b x z=(z-w)*coupled b w z := by
  rw [←transform_pair b hw hz,transform,transform,transform,
    ←integral_sub (resolvent_int hb hM hw hx) (resolvent_int hb hM hz hx)]
  exact integral_congr_ae (.of_forall fun v => by simp only [resolvent];ring)

theorem transform_deriv (hx : Guard x J) (hz : Guard z D) :
    HasDerivAt (transform b x) (-coupled b z z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hh := (coupled_cont hb hM hz hz).neg.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hz.near.filter_mono nhdsWithin_le_nhds] with w hw h
  rw [slope_def_field,transform_inc hb hM hx hz h]
  have hne : w-z≠0 := sub_ne_zero.mpr hw
  field_simp
  ring

end UV.ParityFinish
