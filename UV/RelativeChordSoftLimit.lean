import UV.RelativeChordSoftIdentity
import UV.RelativeChordSoftIsotropy

/-! The nonzero-momentum two-probe response in a growing physical box.
The external harmonic factors occur once at each probe. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell
open UV.FurtherCurvatureShell
open scoped Topology
open private box_packet from UV.RelativeChordDifferentiatedLog

local instance relativeChordSoftLimitMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance relativeChordSoftLimitBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

def boxPolarization (d r m σ e : ℝ) (u : ConeUnitDirection) (p : OSFourSpace) : ℝ :=
  exp (-(2*r*‖p‖)) * ((∑' k,relativePolarization m σ e u p (boxMomentum d k))/(2*π/d)^4)

def continuumPolarization (r m σ e : ℝ) (u : ConeUnitDirection) (p : OSFourSpace) : ℝ :=
  exp (-(2*r*‖p‖)) * ((∫ k,relativePolarization m σ e u p k)/(2*π)^4)

/-- The physical loop integrals and Fourier sums are absolutely convergent
for each fixed transfer, including zero. -/
theorem relative_chord_polarization_integrable {d m σ : ℝ} (hd : 0<d) (hm : 0<m) (hs : 0<σ)
    (e : ℝ) (u : ConeUnitDirection) (p : OSFourSpace) :
    Integrable (relativePolarization m σ e u p) ∧
    Summable (fun k => ‖relativePolarization m σ e u p (boxMomentum d k)‖) := by
  obtain ⟨C,hC,bound⟩ := relative_chord_polarization_bound hm hs e u (norm_nonneg p)
  have hc := (relative_chord_polarization_continuous hm hs e u).comp ((continuous_const (y:=p)).prodMk (continuous_id : Continuous (id : OSFourSpace → OSFourSpace)))
  change Continuous (relativePolarization m σ e u p) at hc
  have weight : Integrable (fun k : TorusMode => C*normalPacketWeight (boxMomentum d k)) Measure.count := by
    simpa only [normalPacketWeight,LinearIsometryEquiv.norm_map] using (box_packet hd).const_mul C
  have lattice : Integrable (fun k : TorusMode => relativePolarization m σ e u p (boxMomentum d k)) Measure.count :=
    weight.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ (fun k => bound p (boxMomentum d k) le_rfl))
  exact ⟨(normal_packet_weight_integrable.const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ (fun k => bound p k le_rfl)),integrable_count_iff.mp lattice⟩

private theorem continuum_zero {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ) (u : ConeUnitDirection) :
    (∫ k,relativePolarization m σ e u 0 k)/(2*π)^4 = deriv (deriv (continuumLogDensity e m σ u)) 0 := by
  rw [(relative_chord_continuum_log_derivatives hm hs e 0 u).2.1.deriv]
  congr 1
  rw [←heatSectorCoordinates.measurePreserving.integral_comp heatSectorCoordinates.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ (relative_chord_polarization_at_zero hm σ e u))

/-- The two equal-unit-polarization probe graphs converge to the second
field derivative of the continuum logarithm as their vector transfer tends
to zero. The harmonic width may be held fixed throughout. -/
theorem relative_chord_continuum_soft_limit {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (r e : ℝ) (u : ConeUnitDirection) :
    Tendsto (continuumPolarization r m σ e u) (𝓝 0) (𝓝 (deriv (deriv (continuumLogDensity e m σ u)) 0)) := by
  let f := relativePolarization m σ e u
  have hc := relative_chord_polarization_continuous hm hs e u
  obtain ⟨C,hC,bound⟩ := relative_chord_polarization_bound hm hs e u (R:=1) zero_le_one
  have hi : Tendsto (fun p => ∫ k,f p k) (𝓝 0) (𝓝 (∫ k,f 0 k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun k => C*normalPacketWeight k)
    · exact Eventually.of_forall fun p => (hc.comp (continuous_const (y:=p) |>.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0:OSFourSpace) zero_lt_one] with p hp
      exact ae_of_all _ (fun k => bound p k (by simpa only [Metric.mem_ball,dist_zero_right] using (Metric.mem_ball.mp hp).le))
    · exact normal_packet_weight_integrable.const_mul C
    · exact ae_of_all _ (fun k => (hc.comp (continuous_id.prodMk (continuous_const (y:=k)))).continuousAt.tendsto)
  have he : Continuous (fun p : OSFourSpace => exp (-(2*r*‖p‖))) := by fun_prop
  rw [←continuum_zero hm hs e u]
  unfold continuumPolarization
  simpa only [norm_zero,mul_zero,neg_zero,exp_zero,one_mul,f] using
    (he.continuousAt (x:=0)).tendsto.mul (hi.div_const ((2*π)^4))

/-- Joint soft and thermodynamic limit, valid in particular along any
nonzero allowed momentum of the shrinking reciprocal lattice tending to
zero. No order of limits or rate comparison is assumed. -/
theorem relative_chord_box_soft_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {d : ι → ℝ} (mesh : Tendsto d l (𝓝 0)) (pos : ∀ᶠ i in l,0<d i)
    {p : ι → OSFourSpace} (soft : Tendsto p l (𝓝 0)) {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
    (r e : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun i => boxPolarization (d i) r m σ e u (p i)) l (𝓝 (deriv (deriv (continuumLogDensity e m σ u)) 0)) := by
  obtain ⟨C,hC,bound⟩ := relative_chord_polarization_bound hm hs e u (R:=1) zero_le_one
  have hi := (moving_riemann_packet mesh pos soft _ (relative_chord_polarization_continuous hm hs e u) hC bound).div_const ((2*π)^4)
  rw [continuum_zero hm hs] at hi
  have he : Continuous (fun q : OSFourSpace => exp (-(2*r*‖q‖))) := by fun_prop
  have h := ((he.continuousAt (x:=0)).tendsto.comp soft).mul hi
  simp only [norm_zero,mul_zero,neg_zero,exp_zero,one_mul] at h
  apply h.congr
  intro i
  dsimp only [boxPolarization,Function.comp_apply]
  rw [div_pow,div_div_eq_mul_div]
  ring

/-- One fourth of the sum over the four orthonormal unit directions gives
the manuscript's fixed-width relative response in the joint limit. -/
theorem relative_chord_box_soft_trace {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {d : ι → ℝ} (mesh : Tendsto d l (𝓝 0)) (pos : ∀ᶠ i in l,0<d i)
    {p : ι → OSFourSpace} (soft : Tendsto p l (𝓝 0)) {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
    (r e : ℝ) (b : OrthonormalBasis (Fin 4) ℝ EuclideanPlaneMomentum) :
    Tendsto (fun i => (∑ j,boxPolarization (d i) r m σ e (softBasisDirection b j) (p i))/4)
      l (𝓝 (relativeSoftResponse e m σ)) := by
  rw [←relative_chord_continuum_hessian_trace hm hs e b]
  exact (tendsto_finset_sum _ (fun j _ => relative_chord_box_soft_limit mesh pos soft hm hs r e (softBasisDirection b j))).div_const 4

/-- At a fixed nonzero Fourier index the allowed momentum tends to zero
as the box grows. The limit is the same radial coefficient in each unit
direction, and the external momentum stays nonzero in every finite box. -/
theorem relative_chord_nonzero_mode_response {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (r e : ℝ)
    (u : ConeUnitDirection) {k : TorusMode} (hk : k≠0) :
    (∀ d : ℝ, 0<d → boxMomentum d k≠0) ∧
      Tendsto (fun d => boxPolarization d r m σ e u (boxMomentum d k)) (𝓝[>] 0)
        (𝓝 (relativeSoftResponse e m σ)) := by
  constructor
  · intro d hd h
    have hv := (smul_eq_zero.mp h).resolve_left hd.ne'
    apply hk
    funext j
    have hj := congrArg (fun q : OSFourSpace => q j) hv
    exact_mod_cast (show (k j:ℝ)=0 from hj)
  have mesh : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have soft : Tendsto (fun d => boxMomentum d k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using mesh.smul_const (ChargedDirichlet.modeVector k)
  rw [←relative_chord_unit_hessian hm hs e u]
  exact relative_chord_box_soft_limit mesh (self_mem_nhdsWithin (s:=Ioi (0:ℝ))) soft hm hs r e u

end UV.RelativeSoft
