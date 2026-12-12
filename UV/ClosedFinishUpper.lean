import UV.ClosedFinishModel
/-! Global moment envelope. After extracting the early Jacobian, one
inverse square at the late time controls both the total mass and the
square of the measured readout on the entire winding sum. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open private split_gaussian from UV.SwitchedReturnWindingSum
open private chordSlope from UV.ClosedReturnRadialObstruction

private theorem lift_bound {d : ℝ} (b : TransverseMode d) (x z : Spatial) {r : ℝ} (hr : 0≤r) :
    |probeLift b x z r| ≤ ‖z‖ := by
  let p := orderedTorusMomentum (fun _ => d) b.winding
  have hyp : |∫ a in (0:ℝ)..1,cos (⟪p,x⟫+a*⟪p,z⟫)| ≤ 1 := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (fun t _ => (Real.norm_eq_abs _).trans_le (abs_cos_le_one (⟪p,x⟫+t*⟪p,z⟫)))
  unfold probeLift
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_right (by positivity) hyp).trans
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr (norm_nonneg p)]))).trans
  simpa [b.polarization.property] using abs_real_inner_le_norm (b.polarization:Spatial) z

theorem early_readout {d : ℝ} (b : TransverseMode d) (x y : Spatial) (r : ℝ) :
    measuredChord b x y r = probeLift b x (sqrt r • y) r := by
  simp only [probeLift,measuredChord,chordSlope,real_inner_smul_right,←mul_assoc]; ring

theorem readout_bound {d T : ℝ} (hT : 0<T) (b : TransverseMode d) (q : ReturnHistory T)
    (hr : 0≤firstR q) (hu : 0≤lastR q) :
    |returnReadout hT b q| ≤ ‖firstLift q‖ + ‖lastLift d q‖ := by
  have bt (s z : ℝ) : |timeBump hT s * z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg (timeBump hT).nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (timeBump hT).le_one
  rw [returnReadout,early_readout]
  exact (abs_add_le _ _).trans
    (add_le_add ((bt _ _).trans (lift_bound _ _ _ hr)) ((bt _ _).trans (lift_bound _ _ _ hu)))

private theorem propagator_prefactor {κ u : ℝ} (hk : 0<κ) (hu : u∈Ioc (0:ℝ) 1) :
    ((4*π*(κ*u))^(3/2:ℝ))⁻¹ ≤ ((4*π*κ)^(3/2:ℝ))⁻¹*u⁻¹^2 := by
  rw [←mul_assoc,Real.mul_rpow (by positivity) hu.1.le,mul_inv_rev,mul_comm,inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Real.rpow_natCast]
  apply inv_anti₀ (Real.rpow_pos_of_pos hu.1 _)
  exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by norm_num)

private theorem heat_pair_bound {κ r u : ℝ} (hk : 0<κ) (hr : r∈Ioc (0:ℝ) 1) (hu : u∈Ioc (0:ℝ) 1)
    (y v : Spatial) :
    let c := (32*κ)⁻¹
    let K := ((4*π*κ)^(3/2:ℝ))⁻¹
    let G := ((2:ℕ).factorial:ℝ)/c^2*exp (2*c)
    let z := sqrt r • y
    let w := v-z
    (1+‖z‖+‖w‖)^2 * twoBandDisplacementDensity (sqrt κ) y *
      twoBandDisplacementDensity (sqrt (κ*u)) w ≤
      K^2*G*(u⁻¹^2*(exp (-c*‖v‖^2)*exp (-(‖y‖^2/(8*κ))))) := by
  intro c K G z w
  have a := split_gaussian hk hr.1 hu.1 hr.2 hu.2 z w 2
  dsimp only at a
  change (1+‖z‖+‖w‖)^2*exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u))) ≤
    G*exp (-c*‖z+w‖^2)*exp (-c*‖z‖^2) at a
  rw [show z+w=v from add_sub_cancel _ _] at a
  have p := a.trans (mul_le_of_le_one_right (by unfold G;positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold c; positivity)) (sq_nonneg _))))
  have q : exp (-((4*κ)⁻¹*‖y‖^2))*exp (-((4*(κ*u))⁻¹*‖w‖^2)) ≤
      exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u)))*exp (-(‖y‖^2/(8*κ))) := by
    rw [←exp_add,←exp_add,exp_le_exp]
    have hz : ‖z‖^2=r*‖y‖^2 := by unfold z;rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.1.le]
    have hp := hr.1
    have hq := hu.1
    rw [hz]
    field_simp
    nlinarith [mul_nonneg hp.le (sq_nonneg ‖w‖)]
  unfold twoBandDisplacementDensity
  rw [sq_sqrt hk.le,sq_sqrt (mul_pos hk hu.1).le]
  let A := (1+‖z‖+‖w‖)^2
  have hk0 : 0≤K := by unfold K;positivity
  calc
    _ = (K*((4*π*(κ*u))^(3/2:ℝ))⁻¹) *
        (A*(exp (-((4*κ)⁻¹*‖y‖^2))*exp (-((4*(κ*u))⁻¹*‖w‖^2)))) := by unfold K A;ring
    _ ≤ (K*(K*u⁻¹^2))*(A*(exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u)))*exp (-(‖y‖^2/(8*κ))))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (propagator_prefactor hk hu) hk0)
        (mul_le_mul_of_nonneg_left q (sq_nonneg _)) (by unfold A;positivity) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc A]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p
        (exp_pos (-(‖y‖^2/(8*κ)))).le) (by positivity : 0≤K*(K*u⁻¹^2))).trans_eq (by ring)
end UV.ClosedReturn
