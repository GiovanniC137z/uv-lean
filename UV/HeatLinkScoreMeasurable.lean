import UV.HeatLinkScoreSource

/-! For every finite projection the marked log terms are measurable and the exact second derivative has the same bound as its central difference. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ)

theorem S_bound (x : Sample) : ‖S hr ha m e s u x‖ ≤ cap (frame hr) ha m e (face hr a s u).M 1 :=
  speed_bound (truncated hr a s x) (face hr a s u) e ha (face hr a s u).hm (face hr a s u).hb

theorem diff_limit (x : Sample) :
    Tendsto (fun t => changeLog (W hr ha m e s u) t x / t^2) (𝓝[≠] (0:ℝ))
      (𝓝 (H hr ha m e s u x)) :=
  ratio (truncated hr a s x) (face hr a s u) e ha

include hR
theorem measurable_score : Measurable (S hr ha m e s u) := by
  have q : Continuous (fun y => speed (face hr a s y) (face hr a s u) e ha m) :=
    continuous_iff_continuousAt.mpr fun y => speeds _ _ e ha (finite_uniform hr a _ y)
      (Variation.constant _ _) (period_gap hr hR)
  exact q.measurable.comp (cut_law s).measurable

theorem measurable_second : Measurable (H hr ha m e s u) := by
  have q : Continuous (fun y => second (face hr a s y) (face hr a s u) e ha m) :=
    continuous_iff_continuousAt.mpr fun y => hessians _ _ e ha (finite_uniform hr a _ y)
      (Variation.constant _ _) (period_gap hr hR)
  exact q.measurable.comp (cut_law s).measurable

theorem log_diff (t : ℝ) (x : Sample) :
    changeLog (W hr ha m e s u) t x =
      delta (logProjected hr ha e m (fun i : s => i.val)) (cut s x) u t :=
  (delta_eq hr hR ha e (fun i : s => i.val) (cut s x) u t).symm

theorem measurable_log (t : ℝ) : Measurable (changeLog (W hr ha m e s u) t) := by
  have q : Continuous (fun y =>
      delta (logProjected hr ha e m (fun i : s => i.val)) y u t) := by
    have := projected_cont hr hR ha e (fun i : s => i.val) m
    unfold delta
    fun_prop
  rw [funext (log_diff (m:=m) hr hR ha e s u t)]
  exact q.measurable.comp (cut_law s).measurable

theorem log_bound {t : ℝ} (z : t ≠ 0) (x : Sample) :
    ‖changeLog (W hr ha m e s u) t x / t^2‖ ≤ weak a hm e * power u := by
  have w := sq_pos_of_ne_zero z
  rw [Real.norm_eq_abs,abs_div,abs_of_pos w,div_le_iff₀ w,log_diff hr hR]
  have k := projected_second hr hR ha hm e (fun i : s => i.val) Subtype.val_injective
    (cut s x) (t • u)
  rw [Volume.power_smul] at k
  exact k.trans_eq (by unfold weak;ring)

theorem H_bound (x : Sample) : ‖H hr ha m e s u x‖ ≤ weak a hm e * power u := by
  refine le_of_tendsto (diff_limit hr ha e s u x).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact log_bound hr hR ha hm e s u (show t≠0 from ht) x


end UV.HeatBulk.Score
