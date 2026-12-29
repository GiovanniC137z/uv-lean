import UV.PhotonLimitProduct

/-! Joint Maxwell limit for two arbitrary scalar test profiles and directions, with the translations kept fixed in the limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


set_option synthInstance.maxHeartbeats 130000
def form (f g:Profile) (v w:Spatial):=∫ z:PairSpace,
  weight f g z*continuum (point v z.1) (point w z.2)

variable (f g:Profile) (v w:Spatial)
theorem free_beam (n:ℕ):
    ⟪(G.beam f v plain).1 n,(G.beam g w plain).1 n⟫=
      ∫ z:PairSpace,weight f g z*⟪(G.S n).sample (point v z.1),(G.S n).sample (point w z.2)⟫:=by
  rw [beam_at,beam_at]
  exact product_pair f g ((G.S n).sample_cont.comp (point_ct v)) ((G.S n).sample_cont.comp (point_ct w))
    ((read G.law n).integrable_comp (G.ray_int f v plain))
    ((read G.law n).integrable_comp (G.ray_int g w plain))

theorem form_limit:
    Tendsto (fun n=>⟪(G.beam f v plain).1 n,(G.beam g w plain).1 n⟫) atTop (𝓝 (form f g v w)):=by
  simp_rw [free_beam]
  apply tendsto_integral_of_dominated_convergence (fun z=>‖weight f g z‖*(cost v*cost w))
  · intro n
    exact ((weight_ct f g).mul ((((G.S n).sample_cont.comp (point_ct v)).comp continuous_fst).inner
      (((G.S n).sample_cont.comp (point_ct w)).comp continuous_snd))).aestronglyMeasurable
  · exact (weight_int _ _).norm.mul_const _
  · intro n
    filter_upwards with z
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans ?_) (norm_nonneg _)
    exact mul_le_mul (sample_size ..) (sample_size ..) (norm_nonneg _) (Real.sqrt_nonneg _)
  filter_upwards with z
  exact (free_limit (S:=G.S) G.large (tendsto_const_nhds (x:=point v z.1))
    (tendsto_const_nhds (x:=point w z.2))).const_mul _

end Family
end Cell
end UV.PhotonLimit
