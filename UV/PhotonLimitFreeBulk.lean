import UV.PhotonLimitSampleFree

/-! Joint convergence of the free covariance under volume growth and movement of either observation. Domination is uniform across the shrinking cells next to the origin. -/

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
variable {J:Type} {l:Filter J} [l.IsCountablyGenerated] {S:J→Cell} {u v:J→Probe} {z w:Probe}

theorem free_limit (p:Tendsto (fun n=>(S n).R) l atTop) (a:Tendsto u l (𝓝 z)) (b:Tendsto v l (𝓝 w)):
    Tendsto (fun i=>⟪(S i).sample (u i),(S i).sample (v i)⟫) l (𝓝 (continuum z w)):=by
  simp_rw [sample_pair,continuum]
  let M:=‖z.2.2‖*‖w.2.2‖+1
  apply tendsto_integral_filter_of_dominated_convergence (fun q=>wall q*M)
  · filter_upwards with i
    exact ((S i).sample_int (u i) (v i)).aestronglyMeasurable
  · filter_upwards [(a.snd_nhds.snd_nhds.norm.mul b.snd_nhds.snd_nhds.norm).eventually
        (gt_mem_nhds (lt_add_one (‖z.2.2‖*‖w.2.2‖)))] with i r
    filter_upwards [no_zero] with q c
    change ‖(elem (u i) (v i) (snap (S i).R q))‖ ≤ wall q*M
    change ‖(u i).2.2‖*‖(v i).2.2‖<M at r
    exact (elem_le (u i) (v i) (snap (S i).R q)).trans (mul_le_mul (fuel_le (S i).hr c) r.le (by positivity) (wall_pos q).le)
  · exact wall_int.mul_const M
  filter_upwards [no_zero] with q c
  have y:Tendsto (fun i=>(snap (S i).R q,u i,v i)) l (𝓝 (q,z,w)) :=
    ((snap_limit q).comp p).prodMk_nhds (a.prodMk_nhds b)
  have e:=(elem_ct q z w c).tendsto.comp y
  simp only [Function.comp_def] at e
  exact e

theorem moving_norm (p:Tendsto (fun n=>(S n).R) l atTop)
    (a:Tendsto u l (𝓝 z)) (b:Tendsto v l (𝓝 z)):
    Tendsto (fun i=>dist ((S i).sample (u i)) ((S i).sample (v i))) l (𝓝 0):=by
  have h:=(((free_limit p a a).sub ((free_limit p a b).const_mul 2)).add (free_limit p b b)).sqrt
  simp only [real_inner_self_eq_norm_sq,←norm_sub_sq_real,sqrt_sq (norm_nonneg _),
    show continuum z z-2*continuum z z+continuum z z=0 by ring,Real.sqrt_zero] at h
  simpa only [dist_eq_norm] using h


end Cell
end UV.PhotonLimit
