import UV.RigidSpatialCurrent
import UV.ContinueTemporalConstantPairings

/-! Dirichlet principle in the actual half-line energy space. Each real
and imaginary Fourier component has the same positive multiplier. The
zero spatial mode has constant multiplier one, so a nonzero constant
boundary value there cannot have a decaying harmonic extension. -/
noncomputable section
namespace UV.RigidFinish
open UV.SectorPlane UV.TemporalRay Real MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

def scaleRay (B:ℝ) (v:NormalEnergyProfile) : NormalEnergyProfile where
  value r := B*v.value r
  slope r := B*v.slope r
  value_L2 := v.value_L2.const_mul _
  slope_L2 := v.slope_L2.const_mul _
  primitive r hr := by
    rw [intervalIntegral.integral_const_mul,v.primitive r hr,mul_add]

private theorem scale_energy (D:NormalChannel) (B:ℝ) (v:NormalEnergyProfile) :
    normalFormEnergy D 0 (scaleRay B v) = B^2 * normalFormEnergy D 0 v := by
  unfold normalFormEnergy
  rw [←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only [normalEnergyDensity,scaleRay]
  ring

/-- The minimizing readout and its uniqueness for arbitrary prescribed
boundary data. The form density is (u')²+‖k‖²u² on the half-line. -/
theorem rigid_mode_minimum (k:Spatial) (hk:k≠0) (B:ℝ) :
    let D := constantCurvatureChannel ‖k‖ 0 (norm_pos_iff.mpr hk) le_rfl
    ∃ u : NormalEnergyProfile, u.value 0=B ∧
      (∀ r≥0,u.value r=B*exp (-r*‖k‖)) ∧ Tendsto u.value atTop (𝓝 0) ∧
      ∀ v:NormalEnergyProfile,v.value 0=B →
        normalFormEnergy D 0 u ≤ normalFormEnergy D 0 v ∧
        (normalFormEnergy D 0 v = normalFormEnergy D 0 u →
          ∀ r≥0,v.value r=u.value r) := by
  intro D
  let W := normalMinimizingTransfer D 0 le_rfl
  let w := W.toNormalProfile.toEnergyProfile
  have w0 : w.value 0=1 := W.boundary_one
  refine ⟨scaleRay B w, by simp [scaleRay,w0],?_,?_,?_⟩
  · intro r hr
    have h := (constant_curvature_readout_flux (norm_pos_iff.mpr hk)
      (c:=0) le_rfl (y:=0) le_rfl hr).1
    change B*W.amplitude r=_
    rw [show W.amplitude r=_ from h]
    simp [sqrt_sq (norm_nonneg k)]
  · simpa only [scaleRay,w,mul_zero,NormalProfile.toEnergyProfile] using
      (normal_amplitude_tendsto_zero W.toNormalProfile).const_mul B
  intro v hv
  rw [scale_energy]
  by_cases b:B=0
  · rw [b,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
    refine ⟨normal_form_energy_nonneg _ le_rfl _,?_⟩
    intro eq r hr
    have h := normal_zero_energy_slope D le_rfl v eq
    have z : (∫ t in (0:ℝ)..r,v.slope t)=0 := by
      rw [intervalIntegral.integral_of_le hr]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h)
    rw [v.primitive r hr,z,hv,b]
    simp [scaleRay]
  have h0 : (scaleRay B⁻¹ v).value 0=1 := by simp [scaleRay,hv,b]
  have base : normalFormEnergy D 0 w ≤ normalFormEnergy D 0 (scaleRay B⁻¹ v) :=
    normal_minimizes_full_form D le_rfl _ h0
  rw [scale_energy,inv_pow] at base
  refine ⟨(le_inv_mul_iff₀ (sq_pos_of_ne_zero b)).mp base,?_⟩
  intro eq r hr
  have e : normalFormEnergy D 0 (scaleRay B⁻¹ v) = normalFormEnergy D 0 w := by
    rw [scale_energy,eq,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 b)]
  have g := (normal_minimizer_unique D le_rfl W _ h0 e).2 r hr
  change B⁻¹*v.value r=w.value r at g
  change v.value r=B*w.value r
  rw [←g,mul_inv_cancel_left₀ b]

theorem rigid_zero_mode {a:ℝ} (ha:0<a) :
    (∫ x:Spatial,Complex.exp (-(⟪x,(0:Spatial)⟫:ℂ)*Complex.I)*(poissonDensity a x:ℂ))=1 := by
  rw [poisson_forward ha]
  simp

theorem rigid_zero_mode_no_decay {B:ℂ} (hb:B≠0) :
    ¬ Tendsto (fun a=>B*∫ x:Spatial,Complex.exp (-(⟪x,(0:Spatial)⟫:ℂ)*Complex.I)*
        (poissonDensity a x:ℂ)) atTop (𝓝 0) := by
  intro h
  apply hb
  apply tendsto_nhds_unique _ h
  apply (tendsto_const_nhds (x:=B)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [rigid_zero_mode ha,mul_one]

end UV.RigidFinish
