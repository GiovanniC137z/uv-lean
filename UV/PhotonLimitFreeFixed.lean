import UV.PhotonLimitSampleFree

/-! At fixed radius the spatially smoothed, time-local probes are continuous in all their real arguments. -/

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


open Mesh
variable {J:Type} {l:Filter J} [l.IsCountablyGenerated] (S:Cell) {u v:J→Probe} {z w:Probe}

theorem fixed_free (a:Tendsto u l (𝓝 z)) (b:Tendsto v l (𝓝 w)):
    Tendsto (fun i=>⟪S.sample (u i),S.sample (v i)⟫) l (𝓝 ⟪S.sample z,S.sample w⟫):=by
  simp_rw [sample_pair]
  let M:=‖z.2.2‖*‖w.2.2‖+1
  apply tendsto_integral_filter_of_dominated_convergence (fun q=>wall q*M)
  · filter_upwards with i
    exact (S.sample_int (u i) (v i)).aestronglyMeasurable
  · filter_upwards [(a.snd_nhds.snd_nhds.norm.mul b.snd_nhds.snd_nhds.norm).eventually
        (gt_mem_nhds (lt_add_one (‖z.2.2‖*‖w.2.2‖)))] with i r
    filter_upwards [no_zero] with q c
    change ‖(elem (u i) (v i) (snap S.R q))‖ ≤ wall q*M
    change ‖(u i).2.2‖*‖(v i).2.2‖<M at r
    exact (elem_le (u i) (v i) (snap S.R q)).trans (mul_le_mul (fuel_le S.hr c) r.le (by positivity) (wall_pos q).le)
  · exact wall_int.mul_const M
  filter_upwards [no_zero] with q c
  by_cases h:snap S.R q=0
  · simp [h,elem_zero];exact tendsto_const_nhds
  have y:Tendsto (fun i=>(snap S.R q,u i,v i)) l (𝓝 (snap S.R q,z,w)) :=
    tendsto_const_nhds.prodMk_nhds (a.prodMk_nhds b)
  have e:=(elem_ct _ z w h).tendsto.comp y
  simp only [Function.comp_def] at e
  exact e


theorem sample_cont:Continuous S.sample:=by
  refine continuous_iff_continuousAt.mpr fun z=>?_
  have a:Tendsto (fun v:Probe=>v) (𝓝 z) (𝓝 z):=tendsto_id
  have b:Tendsto (fun _:Probe=>z) (𝓝 z) (𝓝 z):=tendsto_const_nhds
  have h:=(((S.fixed_free a a).sub ((S.fixed_free a b).const_mul 2)).add (S.fixed_free b b)).sqrt
  simp only [real_inner_self_eq_norm_sq,←norm_sub_sq_real,sqrt_sq (norm_nonneg _),
    show ‖S.sample z‖^2-2*‖S.sample z‖^2+‖S.sample z‖^2=0 by ring,Real.sqrt_zero] at h
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm] using h


end Cell
end UV.PhotonLimit
