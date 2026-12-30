import UV.PairPlaneFrameProjector

/-! Continuous coefficients on a product with the angular data have a uniform soft limit. The unit sphere is compact in the four real sector coordinates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

theorem sphere_compact : CompactSpace Direction := by
  have h : IsCompact {x : Q | ‖x‖ = 1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : Q) 1
  exact isCompact_iff_compactSpace.mp h

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]

theorem uniform_zero (f : C(ℝ × Z,ℂ)) :
    TendstoUniformly (fun r z => f (r,z)) (fun z => f (0,z)) (𝓝[>] (0:ℝ)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mp
    ((f.curry.continuous.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)

theorem uniform_agree (f : C(ℝ × Z,ℂ)) (g : ℝ → Z → ℂ)
    (agree : ∀ r, 0 < r → ∀ z, g r z = f (r,z)) :
    TendstoUniformly g (fun z => f (0,z)) (𝓝[>] (0:ℝ)) := by
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendstoUniformly_iff.mp (uniform_zero f) ε hε] with r hr h
  intro z
  rw [agree r hr]
  exact h z

theorem uniform_divided (f : C(ℝ × Z,ℂ)) (g : ℝ → Z → ℂ)
    (a : ∀ r z, g r z = (r:ℂ)^2 * f (r,z)) :
    TendstoUniformly (fun r z => g r z / (r:ℂ)^2) (fun z => f (0,z)) (𝓝[>] (0:ℝ)) := by
  refine uniform_agree f _ (fun r hr z => ?_)
  rw [a,mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))]

end UV.PairPlane.Diagonal.Screen
