import UV.ContinueVisitOscillatorIntegral
import UV.ContinueVisitCutoffLimit
import UV.RevisionBoundaryBands

/-! Exact leading cutoff cost for a normal state that has a nonzero value
at the marked position, and the finite limit for a nodal Schwartz state. -/
noncomputable section
open Filter MeasureTheory Real Set
open UV.VerifyVisitConnectedJet UV.ContinueVisitCutoffLimit UV.ContinueVisitOscillatorIntegral
open UV.RevisionBoundary
open scoped Topology SchwartzMap
namespace UV.BoundaryPhase
open private zero_node_schwartz_finite from UV.RevisionBoundaryBands

def cutoffCost (δ T : ℝ) (n : ℝ→ℝ) := ∫ x, n x*visitCutoff δ T x

private def scaledKernel (n : ℝ→ℝ) (T δ y : ℝ) :=
  n (sqrt δ*y)*(exp (-(δ*y^2)/T)-exp (-(y^2)))/y^2

private theorem scale_kernel (n : ℝ→ℝ) (T : ℝ) {δ : ℝ} (hd : 0<δ) :
    sqrt δ*cutoffCost δ T n=(2*π)⁻¹*∫ y,scaledKernel n T δ y := by
  let h := sqrt δ
  let G := fun x => n x*visitCutoff δ T x
  have hp : 0<h := sqrt_pos.mpr hd
  have hs : h^2=δ := sq_sqrt hd.le
  have changeVar : (∫ y, G (h*y))=h⁻¹*∫ x,G x := by
    simpa only [abs_of_pos (inv_pos.mpr hp),smul_eq_mul] using Measure.integral_comp_mul_left G h
  have eq : h*(∫ x,G x)=h^2*(∫ y,G (h*y)) := by rw [changeVar]; field_simp
  change h*(∫ x,G x)=_
  rw [eq,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [((countable_singleton (0:ℝ)).ae_notMem volume)] with y hys
  have hy : y≠0 := hys
  have hn : h*y≠0 := mul_ne_zero hp.ne' hy
  have e : (h*y)^2=δ*y^2 := by rw [mul_pow,hs]
  have e' : -(δ*y^2)/δ= -(y^2) := by field_simp
  simp only [G,visitCutoff,if_neg hn,e,e',scaledKernel,hs]
  dsimp only [h]
  field_simp [hy,hd.ne',Real.pi_ne_zero]

/-- The limit uses the exact positive proper-time kernel, including the
factor two from the two half-time heat kernels in the normal line. -/
theorem born_cutoff_leading {n : ℝ→ℝ} (hn : Continuous n) {B T : ℝ}
    (hb : ∀ x,0≤n x ∧ n x≤B) (hT : 0<T) :
    Tendsto (fun δ => sqrt δ*cutoffCost δ T n) (𝓝[>] (0:ℝ)) (𝓝 (n 0/sqrt π)) := by
  have ker := gaussian_difference_profile_integral (b:=1) zero_lt_one
  have limit : Tendsto (fun δ => ∫ y,scaledKernel n T δ y) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y,n 0*gaussianDifferenceProfile 1 y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => B*gaussianDifferenceProfile 1 y)
      (.of_forall fun δ => (show Measurable (scaledKernel n T δ) by unfold scaledKernel; fun_prop).aestronglyMeasurable)
      _ (ker.1.const_mul B)
    · refine ae_of_all _ fun y => ?_
      have cy : Continuous (fun δ => scaledKernel n T δ y) := by unfold scaledKernel; fun_prop
      convert (cy.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1
      simp [scaledKernel,gaussianDifferenceProfile,mul_div_assoc]
    · filter_upwards [eventually_positive_visit_cutoff hT] with δ hδ
      refine ae_of_all _ fun y => ?_
      have bounds : exp (-(y^2))≤exp (-(δ*y^2)/T) ∧ exp (-(δ*y^2)/T)≤1 := by
        constructor
        · apply exp_le_exp.mpr ((le_div_iff₀ hT).mpr _)
          nlinarith only [mul_nonneg (sub_nonneg.mpr hδ.2) (sq_nonneg y)]
        · exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hδ.1.le (sq_nonneg y))) hT.le)
      have zz := hb (sqrt δ*y)
      rw [Real.norm_of_nonneg (show 0≤scaledKernel n T δ y from
        div_nonneg (mul_nonneg zz.1 (sub_nonneg.mpr bounds.1)) (sq_nonneg _))]
      dsimp only [scaledKernel,gaussianDifferenceProfile]
      rw [neg_one_mul,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul zz.2 (sub_le_sub_right bounds.2 _) (sub_nonneg.mpr bounds.1)
        (zz.1.trans zz.2)) (sq_nonneg _)
  have exactLimit := limit.const_mul ((2*π)⁻¹)
  rw [integral_const_mul,ker.2,sqrt_one,mul_one] at exactLimit
  have c : (2*π)⁻¹*(n 0*(2*sqrt π))=n 0/sqrt π := by
    field_simp [Real.pi_ne_zero,(sqrt_pos.mpr Real.pi_pos).ne']
    nlinarith only [sq_sqrt Real.pi_pos.le,congrArg (fun t => n 0*t) (sq_sqrt Real.pi_pos.le)]
  rw [c] at exactLimit
  apply exactLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact (scale_kernel n T hd).symm

theorem born_cutoff_integrable (φ : 𝓢(ℝ,ℂ)) {T δ : ℝ} (hd : 0<δ) (dT : δ≤T) :
    Integrable (fun x => ‖φ x‖^2*visitCutoff δ T x) := by
  have hu := (memLp_two_iff_integrable_sq_norm (φ.memLp 2).1).mp (φ.memLp 2)
  apply (hu.mul_const (visitCutoff δ T 0)).mono'
    ((φ.continuous.norm.pow 2).measurable.mul (visit_cutoff_measurable _ _)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (visit_cutoff_bounds hd dT _).1)]
    exact mul_le_mul_of_nonneg_left (visit_cutoff_bounds hd dT _).2 (sq_nonneg _)

theorem nodal_cutoff_limit (φ : 𝓢(ℝ,ℂ)) (hz : φ 0=0) {T : ℝ} (hT : 0<T) :
    Tendsto (fun δ => cutoffCost δ T (fun x => ‖φ x‖^2)) (𝓝[>] (0:ℝ))
      (𝓝 (densityReturn T (bornDensity φ)).toReal) := by
  let μ := volume.withDensity (bornDensity φ)
  have eq : densityReturn T (bornDensity φ)=integratedNormalReturn T (volume.withDensity (bornDensity φ)) := densityReturn_eq_marked hT ((φ.continuous.norm.pow 2).measurable.ennreal_ofReal)
  have limit := cutoff_visit_moment_tendsto_right hT μ 1
  simp only [pow_one,uncut_visit_first_moment hT] at limit
  change Tendsto _ _ (𝓝 (integratedNormalReturn T (volume.withDensity (bornDensity φ)))) at limit
  rw [←eq] at limit
  apply ((ENNReal.tendsto_toReal (zero_node_schwartz_finite φ hz hT)).comp limit).congr'
  filter_upwards [eventually_positive_visit_cutoff hT] with δ hd
  have pos := fun x => mul_nonneg (sq_nonneg (‖φ x‖)) (visit_cutoff_bounds hd.1 hd.2 x).1
  have hi := born_cutoff_integrable φ hd.1 hd.2
  change (∫⁻ x,ENNReal.ofReal (visitCutoff δ T x) ∂volume.withDensity (bornDensity φ)).toReal=_
  unfold bornDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ ((φ.continuous.norm.pow 2).measurable.ennreal_ofReal)
    (visit_cutoff_measurable δ T).ennreal_ofReal]
  change (∫⁻ x : ℝ, ENNReal.ofReal (‖φ x‖^2)*ENNReal.ofReal (visitCutoff δ T x)).toReal=_
  simp_rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pos),ENNReal.toReal_ofReal (integral_nonneg pos)]
  rfl

end UV.BoundaryPhase
