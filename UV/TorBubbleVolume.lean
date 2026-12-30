import UV.TorBubbleMesh

/-! Taking the actual volume to infinity at fixed positive L,m.
The probe is rounded to a lattice mode, with no bounded transfer
assumption required of the integrable majorant. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace UV.SoftMass.Torus
open EuclideanLattice

theorem point_limit (L : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) (i : Fin 4)
    (Q x : DiracMomentum) :
    Tendsto (fun d => mesh d L m e i (cellPoint d Q) x) (𝓝[>] 0)
      (𝓝 (term L m e i Q x)) := by
  let f := fun z : DiracMomentum × DiracMomentum => term L m e i z.1 z.2
  have hf : ContinuousAt f (Q,x) := by
    unfold f term pair
    apply ContinuousAt.mul (by fun_prop)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h := hf.tendsto.comp ((mesh_point Q).prodMk_nhds (mesh_point x))
  simpa only [f,Function.comp_def,mesh] using h

theorem mesh_limit {L m : ℝ} (hL : 0<L) (hm : 0<m) (e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) :
    Tendsto (fun d => ∫ x,mesh d L m e i (cellPoint d Q) x) (𝓝[>] 0)
      (𝓝 (∫ x,term L m e i Q x)) := by
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d ∧ d≤1 :=
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume,
      ‖mesh d L m e i (cellPoint d Q) x‖ ≤ meshCover 1 L m e x := by
    filter_upwards [hl] with d hd
    exact ae_of_all _ (mesh_bound hL hm hd.1 hd.2 e i (cellPoint d Q))
  exact tendsto_integral_filter_of_dominated_convergence (meshCover 1 L m e)
    (.of_forall fun d => (mesh_meas d L m e i (cellPoint d Q)).aestronglyMeasurable)
    hb (mesh_integrable hL 1 m e) (ae_of_all _ (point_limit L hm e i Q))

theorem volume_limit {L m : ℝ} (hL : 0<L) (hm : 0<m) (e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) :
    Tendsto (fun d => ((∑' k : Index 4, d^4*term L m e i (cellPoint d Q) (gridPoint d k):ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (transverse L m e i Q)) := by
  have h := (mesh_limit hL hm e i Q).ofReal
  rw [transverse]
  simp_rw [←term_eq,integral_complex_ofReal]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [(mesh_sum hL hm hd e i (cellPoint d Q)).tsum_eq]

end UV.SoftMass.Torus
