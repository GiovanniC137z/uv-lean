import UV.PhotonLimitJoint

/-! Before smearing, point probes converge with uniform control across the whole sequence. The resulting section is norm-continuous. -/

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


open scoped BoundedContinuousFunction
open BoundedContinuousFunction
def cost (v:Spatial):=√((∫ q,wall q)*(‖v‖*‖v‖))

theorem sample_size (S:Cell) (z:Probe):‖S.sample z‖≤cost z.2.2:=
  le_sqrt_of_sq_le (S.uniform_sq _)
def series (z:Probe):ℕ→ᵇInput:=mkOfBound
    ⟨fun n=>(G.S n).sample z,continuous_of_discreteTopology⟩ (cost z.2.2+cost z.2.2)
    (fun _ _=>(dist_le_norm_add_norm ..).trans (add_le_add (sample_size ..) (sample_size ..)))
theorem series_norm (z:Probe):‖G.series z‖≤cost z.2.2:=by
  apply (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr
  exact fun n=>sample_size (G.S n) z

theorem uniform (z:Probe) (ε:ℝ) (p:0<ε):
    ∀ᶠ y in 𝓝 z,∀ n,dist ((G.S n).sample z) ((G.S n).sample y)≤ε:=by
  let S:=G.S
  have r:=G.large
  let l:=𝓝 z ×ˢ (atTop:Filter ℕ)
  have m:Tendsto (fun x:Probe×ℕ=>dist ((S x.2).sample z) ((S x.2).sample x.1)) l (𝓝 0):=
    moving_norm (J:=Probe×ℕ) (S:=fun x=>S x.2) (l:=l) (u:=fun _=>z) (v:=Prod.fst) (z:=z) (r.comp tendsto_snd) tendsto_const_nhds tendsto_fst
  obtain ⟨P,b,Q,c,u⟩:=eventually_prod_iff.mp (m.eventually (gt_mem_nhds p))
  obtain ⟨N,f⟩:=eventually_atTop.mp c
  have t:∀ᶠ x in 𝓝 z,∀ i∈Iio N,dist ((S i).sample z) ((S i).sample x)<ε:=by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro i _
    have v:=((S i).sample_cont.tendsto z).dist (tendsto_const_nhds (x:=(S i).sample z))
    rw [dist_self] at v
    exact (v.eventually (gt_mem_nhds p)).mono fun _ h=>by rw [dist_comm];exact h
  filter_upwards [b,t] with y g w
  intro n
  rcases lt_or_ge n N with h|h
  · exact (w _ h).le
  exact (u g (f _ h)).le

theorem series_cont:Continuous G.series:=by
  refine continuous_iff_continuousAt.mpr fun z=>Metric.tendsto_nhds.mpr fun ε p=>?_
  filter_upwards [G.uniform z (ε/2) (by linarith)] with y r
  rw [dist_comm]
  exact ((BoundedContinuousFunction.dist_le (by linarith:0≤ε/2)).mpr r).trans_lt (by linarith)

end Family
end Cell
end UV.PhotonLimit
