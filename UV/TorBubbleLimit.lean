import UV.TorBubbleMajorant

/-! Lattice limit with fixed transfer. No continuum replacement
of a singular endpoint and no infrared exclusion of lattice cells. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology RealInnerProductSpace
namespace UV.SoftMass.Torus
open EuclideanLattice

theorem mesh_point (x : DiracMomentum) :
    Tendsto (fun L => cellPoint L x) (𝓝[>] 0) (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul ((↑(4:ℕ):ℝ)+1)
  rw [mul_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [norm_sub_rev]
  exact cell_point_distance hL x

theorem sample_point (m e : ℝ) (i : Fin 4) (Q : DiracMomentum)
    {x : DiracMomentum} (hx : x ≠ 0) :
    Tendsto (fun L => sample L m e i Q x) (𝓝[>] 0) (𝓝 (term 1 0 e i 0 x)) := by
  let f := fun t : ℝ × DiracMomentum => term 1 (t.1*m) e i (t.1 • Q) t.2
  have hd : (‖x‖^2+((0:ℝ)*m)^2)*(‖x+(0:ℝ) • Q‖^2+((0:ℝ)*m)^2) ≠ 0 := by
    simp [hx]
  have hc : ContinuousAt f (0,x) := by
    unfold f term pair
    apply ContinuousAt.mul (by fun_prop)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have h : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have r := hc.tendsto.comp (h.prodMk_nhds (mesh_point x))
  simpa only [f,Function.comp_def,zero_mul,zero_smul] using r

theorem bubble_limit {m : ℝ} (hm : 0 < m) (e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Tendsto (fun L => L^2 * bubble L m e i Q) (𝓝[>] 0) (𝓝 (-e^2/(64*π^2))) := by
  have hl : ∀ᶠ L in 𝓝[>] (0:ℝ), 0<L ∧ L≤1 :=
    (show ∀ᶠ L in 𝓝[>] (0:ℝ), 0 < L from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))
  have hnz : ∀ᵐ x : DiracMomentum ∂volume, x ≠ 0 := by simp [ae_iff]
  have hb : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume, ‖sample L m e i Q x‖ ≤ cover m e Q x := by
    filter_upwards [hl] with L h
    filter_upwards [hnz] with x hx
    exact sample_bound hm h.1 h.2 e i Q hx
  have hp : ∀ᵐ x ∂volume, Tendsto (fun L => sample L m e i Q x) (𝓝[>] 0)
      (𝓝 (term 1 0 e i 0 x)) := by
    filter_upwards [hnz] with x hx
    exact sample_point m e i Q hx
  have h := tendsto_integral_filter_of_dominated_convergence (cover m e Q)
    (.of_forall fun L => (sample_measurable L m e i Q).aestronglyMeasurable)
    hb (cover_integrable m e Q) hp
  rw [term_zero] at h
  refine h.congr' ?_
  filter_upwards [hl,hb] with L hL b
  have hi := (cover_integrable m e Q).mono' (sample_measurable L m e i Q).aestronglyMeasurable b
  rw [←(sample_sum hL.1 i Q hi).tsum_eq,tsum_mul_left,bubble]

end UV.SoftMass.Torus
