import UV.HeatBulkGainLimit

/-! A compactness argument makes the strict estimate simultaneous in all unit polarizations, without choosing a measurable frame on the sphere. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
open Soft
open scoped Classical
variable (k:MeanZeroMode) (u:ConeUnitDirection)

theorem polar_compact (w:ℕ→ConeUnitDirection):
    ∃ u:ConeUnitDirection,∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 u):=by
  have b (n:ℕ):(w n).val∈Metric.sphere (0:EuclideanPlaneMomentum) 1:=by
    simp [(w n).property]
  obtain ⟨v,t,φ,g,f⟩:=(isCompact_sphere _ _).tendsto_subseq b
  exact ⟨⟨v,by simpa [Metric.mem_sphere] using t⟩,φ,g,tendsto_subtype_rng.mpr f⟩

include hm ha in
theorem cone_limit {t:ℕ→ℝ} (h:Tendsto t atTop atTop)
    {q:ℕ→V} {p:V} (hp:Tendsto q atTop (𝓝 p)) (z:p≠0)
    {r c:ℝ} (hd:descent m a r c) (b:‖p‖<r):
    ∀ᶠ n in atTop,∀ w:ConeUnitDirection,⟪q n,(lockedUnit w).val⟫=0 →
      gain m a (t n) w (q n)< -2*c:=by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push Not at bad
  choose j hj v hv l using bad
  have a₀:Tendsto j atTop atTop:=tendsto_atTop_mono hj tendsto_id
  obtain ⟨u,φ,g,f⟩:=polar_compact v
  have s:=a₀.comp g.tendsto_atTop
  have d:⟪p,(lockedUnit u).val⟫=0:=by
    have l:=UV.HeatMaxwell.heatSectorCoordinates.continuous.tendsto u.val
    have y:=(hp.comp s).inner (𝕜:=ℝ) (l.comp (tendsto_subtype_rng.mp f))
    exact tendsto_nhds_unique y (tendsto_const_nhds.congr fun n=>(hv (φ n)).symm)
  obtain ⟨n,x⟩:=(gain_eventually ha hm u (h.comp s) f (hp.comp s) z hd b d).exists
  exact (l (φ n)).not_gt x

end Volume
end UV.HeatBulk
