import UV.MagneticRatePhysical
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniqueness among strongly continuous contraction semigroups with
the specified generator. A right derivative suffices. In particular
the argument does not require operator-norm continuity at time zero. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


/-- Time evolution on the closed positive time axis. -/
structure Flow (U : ℝ → NOp) : Prop where
  initial : U 0=1
  step : ∀ s t,0≤s → 0≤t → U (s+t)=U s*U t
  strong : ∀ v T,ContinuousOn (fun t => U t v) (Icc 0 T)
  bound : ∀ t,0<t → ‖U t‖≤1

variable {U V : ℝ → NOp} {v w : ModeSpace} {s T : ℝ}

theorem Flow.contraction (h : Flow U) (hs : 0≤s) (v : ModeSpace) :
    ‖U s v‖≤‖v‖ := by
  rcases hs.eq_or_lt with h0|hp
  · subst s;simp [h.initial]
  exact ((U s).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (h.bound s hp)
    (norm_nonneg v)).trans_eq (one_mul _))

theorem Flow.slope (h : Flow U) :
    HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0 ↔
      Tendsto (fun t : ℝ => t⁻¹ • (U t v - v)) (𝓝[>] 0) (𝓝 (-w)) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have he : _root_.slope (fun t => U t v) 0 = fun t : ℝ => t⁻¹ • (U t v-v) := by
    funext t
    rw [slope_def_module,sub_zero,h.initial,ContinuousLinearMap.one_apply]
  rw [he]

theorem Flow.transport (h : Flow U) (hs : 0≤s)
    (hv : HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) :
    HasDerivWithinAt (fun t => U t (U s v)) (-(U s w)) (Ioi 0) 0 := by
  have hl := ((U s).continuous.tendsto _).comp (h.slope.mp hv)
  rw [map_neg] at hl
  rw [h.slope]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,(U s).map_smul_of_tower,map_sub,
    ←ContinuousLinearMap.mul_apply,←h.step s t hs (le_of_lt ht),add_comm,
    h.step t s (le_of_lt ht) hs,ContinuousLinearMap.mul_apply]

def meeting (U V : ℝ → NOp) (v : ModeSpace) (T s : ℝ) :=
  U (T-s) (V s v)

theorem Flow.meeting_cont (h : Flow U) (g : Flow V) (v : ModeSpace) (T : ℝ) :
    ContinuousOn (meeting U V v T) (Icc 0 T) := by
  intro s hs
  have hu : ContinuousOn (fun y => U (T-y) (V s v)) (Icc 0 T) :=
    (h.strong (V s v) T).comp (by fun_prop : ContinuousOn (fun y => T-y) (Icc 0 T))
      (fun _ hy => ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩)
  have ha := tendsto_iff_dist_tendsto_zero.mp (g.strong v T s hs).tendsto
  have hb := tendsto_iff_dist_tendsto_zero.mp (hu s hs).tendsto
  have hc := ha.add hb
  rw [zero_add] at hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply (dist_triangle _ (U (T-y) (V s v)) _).trans
  refine add_le_add ?_ le_rfl
  rw [meeting,dist_eq_norm,dist_eq_norm,←map_sub]
  exact h.contraction (sub_nonneg.mpr hy.2) _

theorem Flow.meeting_right (h : Flow U) (g : Flow V) (hs : s∈Ico 0 T)
    (hu : HasDerivWithinAt (fun t => U t (V s v)) (-w) (Ioi 0) 0)
    (hv : HasDerivWithinAt (fun t => V t (V s v)) (-w) (Ioi 0) 0) :
    HasDerivWithinAt (meeting U V v T) 0 (Ici s) s := by
  have hz := (g.slope.mp hv).sub (h.slope.mp hu)
  rw [sub_self] at hz
  have ht : Tendsto (fun y => y-s) (𝓝[>] s) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc := (show Continuous (fun y : ℝ => y-s) by fun_prop).tendsto s
    rw [sub_self] at hc
    refine ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_pos.mpr (show s<y from hy)
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hh := (hz.comp ht).norm
  rw [norm_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [Ioo_mem_nhdsGT hs.2] with y hy
  have hy' := sub_nonneg.mpr hy.1.le
  have hx := sub_nonneg.mpr hy.2.le
  have he : meeting U V v T y-meeting U V v T s =
      U (T-y) (V (y-s) (V s v)-U (y-s) (V s v)) := by
    have hv' : V (y-s) (V s v)=V y v := by
      rw [←ContinuousLinearMap.mul_apply,←g.step _ _ hy' hs.1,sub_add_cancel]
    have hu' : U (T-y) (U (y-s) (V s v))=U (T-s) (V s v) := by
      rw [←ContinuousLinearMap.mul_apply,←h.step _ _ hx hy',sub_add_sub_cancel]
    rw [meeting,meeting,map_sub,hv',hu']
  simp only [Function.comp_apply,slope_def_module,he,←(U (T-y)).map_smul_of_tower,
    ←smul_sub,sub_sub_sub_cancel_right]
  exact h.contraction hx _

end UV.HorizontalField
