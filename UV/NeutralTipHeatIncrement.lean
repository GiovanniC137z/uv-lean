import UV.NeutralTipGroundKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import UV.AlternatingExp

/-! Short-time displacement estimates for the transition law of the neutral
quartic radial ground state. The generator acts on the half-density in dr. -/
noncomputable section
namespace UV.OpticalPairVolume

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open MeasureTheory Set Filter Real
open scoped Topology ComplexInnerProductSpace ComplexConjugate ENNReal
open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

private abbrev u := neutralEigenfunction neutralFrequency
private abbrev E := neutralFrequency^2
private abbrev G := complexNeutralGreen

private theorem on_interval : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

private def wave (f : ℝ → ℝ) (h : Continuous f) : RadialL2 :=
  radialComplexLift (regularRadial f h)

private theorem wave_coe (f : ℝ → ℝ) (h : Continuous f) :
    (wave f h : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (f r : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (regularRadial f h), regularRadial_coe f h]
    with r hr hr'
  exact hr.trans (congrArg Complex.ofReal hr')

/-- Multiplying the ground half-density by a twice differentiable test
with continuous second derivative puts it in the actual generator domain.
The Green inverse has the indicated commutator with multiplication. -/
theorem neutral_green_ground_multiplier {p q a : ℝ → ℝ}
    (dp : ∀ r, HasDerivAt p (q r) r) (dq : ∀ r, HasDerivAt q (a r) r)
    (ca : Continuous a) :
    ∃ f v : RadialL2, complexNeutralGreen f = v ∧
      ((v : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (p r * u r : ℝ)) ∧
      ((f : ℝ → ℂ) =ᵐ[radialMeasure] fun r =>
        (E*p r*u r - 2*q r*deriv u r - a r*u r : ℝ)) := by
  have cu := UV.OpticalPairVolume.smooth_neutral_mode neutralFrequency
  have cu' := (contDiff_infty_iff_deriv.mp cu).2
  have du r := (cu.differentiable (by simp) r).hasDerivAt
  have du' r := (cu'.differentiable (by simp) r).hasDerivAt
  have cp := continuous_iff_continuousAt.mpr fun r => (dp r).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun r => (dq r).continuousAt
  let h := fun r => p r*u r
  let f := fun r => E*p r*u r - 2*q r*deriv u r - a r*u r
  have ch : Continuous h := cp.mul cu.continuous
  have cf : Continuous f := ((continuous_const.mul cp |>.mul cu.continuous).sub
    ((continuous_const.mul cq).mul cu'.continuous)).sub (ca.mul cu.continuous)
  refine ⟨wave f cf,wave h ch,?_,wave_coe h ch,wave_coe f cf⟩
  unfold wave
  rw [complex_neutral_green_lift]
  congr 1
  apply Lp.ext
  filter_upwards [radial_green_operator_apply (regularRadial f cf),regularRadial_coe h ch,
    on_interval] with r hr hw interior
  rw [hr,hw,integral_congr_ae ((regularRadial_coe f cf).mono fun s hs =>
    congrArg (neutralGreen r s * ·) hs),←intervalIntegral.integral_of_le zero_le_one]
  apply neutral_green_solves (fun x => (dp x).mul (du x))
    (fun x => ((dq x).mul (du x)).add ((dp x).mul (du' x))) cf
    (by simp [neutral_first_regular_mode.2.2.1]) _ interior
  intro x hx
  have eqn := neutral_first_regular_mode.2.2.2.2 x hx
  dsimp [f]
  linear_combination p x * eqn

private def remFun (t x : ℝ) := x * ((inverseHeat t x - 1) * x) + t*x

private theorem remainder_bound {t : ℝ} (ht : 0<t) {x : ℝ} (hx : 0≤x) :
    ‖remFun t x‖ ≤ t^2/2 := by
  rcases hx.eq_or_lt with rfl | pos
  · simp only [remFun,mul_zero,add_zero,norm_zero]
    positivity
  let y := t/x
  have tay := UV.exp_neg_signed_taylor_remainder (div_nonneg ht.le pos.le) 1
  norm_num [Finset.sum_range_succ,Nat.factorial] at tay
  have h : remFun t x=x^2*(exp (-y)-(1+-y)) := by
    rw [remFun,inverseHeat_positive_energy pos ht]
    dsimp [y]
    rw [neg_div]
    field_simp
    ring
  rw [h,norm_mul,Real.norm_of_nonneg (sq_nonneg x),Real.norm_of_nonneg (by
    dsimp [y]; linarith only [tay.1])]
  calc
    _ ≤ x^2 * (y^2/2) := mul_le_mul_of_nonneg_left (by dsimp [y]; linarith only [tay.2]) (sq_nonneg _)
    _ = _ := by dsimp [y]; field_simp

private def heatRemainder (t : ℝ) := G * ((neutralFriedrichsHeat t - 1) * G) + t • G

/-- Uniform second-order remainder after applying the Green inverse to both
test vectors. The estimate includes the zero end of the inverse spectrum. -/
theorem neutral_heat_remainder_norm {t : ℝ} (ht : 0<t) :
    ‖complexNeutralGreen * ((neutralFriedrichsHeat t - 1) * complexNeutralGreen)
      + t • complexNeutralGreen‖ ≤ t^2/2 := by
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have hh := (UV.SeamResummed.heat_diff t).continuous
  have eqn : cfc (remFun t) G = heatRemainder t := by
    unfold remFun heatRemainder neutralFriedrichsHeat
    rw [cfc_add G (fun x => x*((inverseHeat t x-1)*x)) (fun x => t*x) ((continuous_id.mul ((hh.sub continuous_const).mul continuous_id)).continuousOn)
      ((continuous_const.mul continuous_id).continuousOn),
      cfc_mul (fun x : ℝ => x) (fun x => (inverseHeat t x-1)*x) G continuousOn_id ((hh.sub continuous_const).mul continuous_id).continuousOn,
      cfc_mul (fun x => inverseHeat t x-1) (fun x : ℝ => x) G (hh.sub continuous_const).continuousOn continuousOn_id,
      cfc_sub (inverseHeat t) (fun _ => 1) G hh.continuousOn continuousOn_const,cfc_const_one ℝ G sa,
      cfc_id' ℝ G sa,cfc_const_mul_id t G sa]
  change ‖heatRemainder t‖ ≤ _
  rw [←eqn]
  apply norm_cfc_le (by positivity)
  intro x hx
  exact remainder_bound ht (spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx)

private theorem green_pair (x y : RadialL2) : ⟪x,G y⟫ = ⟪G x,y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    complex_neutral_green_isPositive.isSelfAdjoint.star_eq]

private theorem real_remainder (t : ℝ) (f g : RadialL2) :
    (⟪f,heatRemainder t g⟫).re =
      (⟪G f,neutralFriedrichsHeat t (G g)⟫).re - (⟪G f,G g⟫).re +
      t*(⟪G f,g⟫).re := by
  change (⟪f,G (neutralFriedrichsHeat t (G g)-G g)+(t:ℂ) • G g⟫).re=_
  rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,green_pair,green_pair,
    inner_sub_right,Complex.sub_re]

private def powerWave (k : ℕ) (r : ℝ) := r^k * u r
private def powerSource (k : ℕ) (r : ℝ) :=
  E*r^k*u r - 2*((k:ℝ)*r^(k-1))*deriv u r - ((k:ℝ)*((k-1:ℕ):ℝ)*r^(k-1-1))*u r

private theorem power_domain (k : ℕ) : ∃ f : RadialL2,
    ((G f : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (powerWave k r : ℂ)) ∧
    ((f : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (powerSource k r : ℂ)) := by
  have dq (x : ℝ) : HasDerivAt (fun r : ℝ => (k:ℝ)*r^(k-1))
      ((k:ℝ)*((k-1:ℕ):ℝ)*x^(k-1-1)) x := by
    simpa only [mul_assoc] using (hasDerivAt_pow (k-1) x).const_mul (k:ℝ)
  obtain ⟨f,v,hg,hv,hf⟩ := neutral_green_ground_multiplier (hasDerivAt_pow k) dq (by fun_prop)
  exact ⟨f,hg ▸ hv,hf⟩

private def source (k : ℕ) := (power_domain k).choose
private theorem source_data (k : ℕ) :
    ((G (source k) : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (powerWave k r : ℂ)) ∧
    ((source k : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (powerSource k r : ℂ)) :=
  (power_domain k).choose_spec

private def coeff : Fin 5 → ℝ := ![1,-4,6,-4,1]

private theorem fourth_expansion (r s : ℝ) :
    (s-r)^4 = ∑ i : Fin 5, coeff i * (r^(4-i.val)*s^i.val) := by
  simp [Fin.sum_univ_succ,coeff]
  ring

private theorem coincident_sum (r : ℝ) :
    (∑ i : Fin 5, coeff i*(powerWave (4-i.val) r*powerWave i.val r))=0 ∧
    (∑ i : Fin 5, coeff i*(powerWave (4-i.val) r*powerSource i.val r))=0 := by
  constructor <;> norm_num [Fin.sum_univ_succ,coeff,powerWave,powerSource] <;> ring

private theorem real_pair_read {x y : RadialL2} {a b : ℝ → ℝ}
    (hx : (x : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (a r : ℂ))
    (hy : (y : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (b r : ℂ)) :
    (⟪x,y⟫).re = ∫ r,a r*b r ∂radialMeasure := by
  rw [L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) x y)]
  apply integral_congr_ae
  filter_upwards [hx,hy] with r hr hs
  simp only [RCLike.inner_apply,hr,hs,Complex.conj_ofReal,←Complex.ofReal_mul,RCLike.re_eq_complex_re,Complex.ofReal_re]
  ring

private theorem real_pair_integrable {x y : RadialL2} {a b : ℝ → ℝ}
    (hx : (x : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (a r : ℂ))
    (hy : (y : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (b r : ℂ)) :
    Integrable (fun r => a r*b r) radialMeasure := by
  apply (Complex.reCLM.integrable_comp (L2.integrable_inner x y)).congr
  filter_upwards [hx,hy] with r hr hs
  change (inner ℂ (x r) (y r)).re = _
  simp only [RCLike.inner_apply,hr,hs,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

private theorem matrix_cancellation (j : Fin 5 → RadialL2) (b : Fin 5 → ℝ → ℝ)
    (hj : ∀ i, (j i : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (b i r : ℂ))
    (hz : ∀ r, (∑ i : Fin 5, coeff i*(powerWave (4-i.val) r*b i r))=0) :
    (∑ i : Fin 5, coeff i*(⟪G (source (4-i.val)),j i⟫).re)=0 := by
  simp_rw [fun i => real_pair_read (source_data (4-(i:Fin 5).val)).1 (hj i),←integral_const_mul]
  rw [←integral_finset_sum,show (fun r => ∑ i : Fin 5, coeff i*(powerWave (4-i.val) r*b i r)) =
    fun _ => 0 from funext hz,integral_zero]
  exact fun i _ => (real_pair_integrable (source_data (4-i.val)).1 (hj i)).const_mul _

private def moment (t : ℝ) (j k : ℕ) :=
  (⟪G (source j),neutralFriedrichsHeat t (G (source k))⟫).re

private def remainderConstant : ℝ :=
  ∑ i : Fin 5, |coeff i| * (‖source (4-i.val)‖*‖source i.val‖/2)

private theorem fourth_matrix_bound {t : ℝ} (ht : 0<t) :
    (∑ i : Fin 5, coeff i * moment t (4-i.val) i.val) ≤ remainderConstant*t^2 := by
  have zero0 := matrix_cancellation (fun i => G (source i.val)) (fun i => powerWave i.val)
    (fun i => (source_data i.val).1) (fun r => (coincident_sum r).1)
  have zero1 := matrix_cancellation (fun i => source i.val) (fun i => powerSource i.val)
    (fun i => (source_data i.val).2) (fun r => (coincident_sum r).2)
  have eqn : (∑ i : Fin 5, coeff i * (⟪source (4-i.val),heatRemainder t (source i.val)⟫).re)=
      ∑ i : Fin 5, coeff i * moment t (4-i.val) i.val := by
    simp_rw [real_remainder,mul_add,mul_sub,show ∀ (a b : ℝ), a*(t*b)=t*(a*b) by intros; ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,zero0,zero1,sub_zero,mul_zero,add_zero]
    rfl
  rw [←eqn,remainderConstant,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let f := source (4-i.val)
  let g := source i.val
  have D : ‖heatRemainder t‖ ≤ t^2/2 := neutral_heat_remainder_norm ht
  have m : |(⟪f,heatRemainder t g⟫).re| ≤ ‖f‖*((t^2/2)*‖g‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (((heatRemainder t).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right D (norm_nonneg _))) (norm_nonneg _)))
  exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left m (abs_nonneg _)).trans_eq (by dsimp [f,g]; ring))


open UV.NeutralTipCharge UV.OpticalCurrentCone ProbabilityTheory
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  UV.OpticalPairVolume.prepared_weight_measurable UV.OpticalPairVolume.density_row
  UV.OpticalPairVolume.measurable_density_row UV.OpticalPairVolume.transition_density_ae
  UV.OpticalPairVolume.heat_kernel_integrable_mul from UV.NeutralTipGroundKernel

private abbrev groundLaw := quarticRadiusLaw neutralChargeDensity
private local instance : IsProbabilityMeasure groundLaw := neutral_density_data.1
private def Z := (sqrt (∫ y,y^4*regularProfile y^2 ∂interior))^2
private theorem prepared_density {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    (UV.OpticalPairVolume.preparedWeight r).toReal=u r^2/Z := by
  unfold UV.OpticalPairVolume.preparedWeight
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold neutralProfile regularProfile Z
  rw [div_pow,div_pow,←mul_div_assoc]
  congr 1
  field_simp [hr.1.ne']

/-- Joint law at two times separated by a positive lag, using the actual
normalized preparation and its Friedrichs transition kernel. -/
def neutralGroundPairLaw (t : ℝ) : Measure (ℝ×ℝ) := groundLaw ⊗ₘ neutralGroundKernel t

theorem neutral_ground_pair_probability {t : ℝ} (ht : 0<t) :
    IsProbabilityMeasure (neutralGroundPairLaw t) := by
  letI := neutral_ground_kernel_markov ht
  unfold neutralGroundPairLaw
  infer_instance

private theorem pair_interior (t : ℝ) :
    ∀ᵐ x ∂neutralGroundPairLaw t, x∈Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
  apply Measure.ae_compProd_of_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)
  have hg : ∀ᵐ r ∂groundLaw, r∈Ioo (0:ℝ) 1 := by
    change ∀ᵐ r ∂quarticRadiusLaw neutralChargeDensity, _
    rw [UV.OpticalPairVolume.prepared_weight_measure]
    exact (withDensity_absolutelyContinuous ..).ae_le on_interval
  filter_upwards [hg] with r hr
  rw [neutral_ground_kernel_interior t hr]
  filter_upwards [(show ∀ᵐ s ∂radialMeasure.withDensity (fun s => ENNReal.ofReal (neutralGroundTransition t r s)), s∈Ioo (0:ℝ) 1 from
    (withDensity_absolutelyContinuous ..).ae_le on_interval)] with s hs
  exact ⟨hr,hs⟩

private theorem pair_power_integrable {t : ℝ} (ht : 0<t) (j k : ℕ) :
    Integrable (fun x : ℝ×ℝ => x.1^j*x.2^k) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  apply Integrable.of_bound (C:=1) (by fun_prop)
  filter_upwards [pair_interior t] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.1.le _) (pow_nonneg hx.2.1.le _))]
  exact mul_le_one₀ (pow_le_one₀ hx.1.1.le hx.1.2.le) (pow_nonneg hx.2.1.le _)
    (pow_le_one₀ hx.2.1.le hx.2.2.le)

private theorem heat_moment_row {t : ℝ} (ht : 0<t) (k : ℕ) :
    ∀ᵐ r ∂radialMeasure,
      (neutralFriedrichsHeat t (G (source k)) r).re =
        ∫ s,(neutralFriedrichsKernel t r s).re*powerWave k s ∂radialMeasure := by
  let v := G (source k)
  filter_upwards [neutral_friedrichs_kernel_action ht v] with r hr
  rw [hr,←RCLike.re_eq_complex_re,←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r v)]
  apply integral_congr_ae
  filter_upwards [(source_data k).1] with s hv
  rw [show v s=(powerWave k s:ℂ) from hv,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem row_moment {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) (k : ℕ) :
    (∫ s,s^k ∂neutralGroundKernel t r)=
      (exp (t*E)/u r)*(∫ s,(neutralFriedrichsKernel t r s).re*powerWave k s ∂radialMeasure) := by
  rw [UV.OpticalPairVolume.density_row t hr,integral_withDensity_eq_integral_toReal_smul
    (UV.OpticalPairVolume.measurable_density_row t r) ((UV.OpticalPairVolume.transition_density_ae t hr).mono
      fun s hs => hs ▸ ENNReal.ofReal_lt_top) _,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,on_interval] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul]
  unfold neutralGroundTransition powerWave
  ring

private theorem moment_read {t : ℝ} (ht : 0<t) (j k : ℕ) :
    (∫ x, x.1^j*x.2^k ∂neutralGroundPairLaw t)=(exp (t*E)/Z)*moment t j k := by
  letI := neutral_ground_kernel_markov ht
  let v := G (source k)
  let w := G (source j)
  have read : moment t j k =
      ∫ r,powerWave j r*(neutralFriedrichsHeat t v r).re ∂radialMeasure := by
    unfold moment
    rw [L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) w (neutralFriedrichsHeat t v))]
    apply integral_congr_ae
    filter_upwards [(source_data j).1] with r h
    change RCLike.re (inner ℂ (w r) (neutralFriedrichsHeat t v r))=_
    rw [RCLike.inner_apply,show w r=(powerWave j r:ℂ) from h,Complex.conj_ofReal,
      RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rw [neutralGroundPairLaw,Measure.integral_compProd (pair_power_integrable ht j k)]
  change (∫ r,∫ s,r^j*s^k ∂neutralGroundKernel t r ∂quarticRadiusLaw neutralChargeDensity)=_
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    read,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [on_interval,heat_moment_row ht k] with r hr h
  rw [integral_const_mul,row_moment ht hr,prepared_density hr,smul_eq_mul,
    ←show (neutralFriedrichsHeat t v r).re=_ from h]
  unfold powerWave
  have ur := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
  field_simp [ur]

/-- Uniform fourth displacement bound for the stationary two-time law of
the manuscript's normalized ground state on every bounded time interval. -/
theorem neutral_ground_fourth_increment (T : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 0<t → t≤T →
      (∫ x,(x.2-x.1)^4 ∂neutralGroundPairLaw t) ≤ C*t^2 := by
  have hZ : 0≤Z := sq_nonneg _
  have hC : 0≤remainderConstant := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨exp (T*E)/Z*remainderConstant,mul_nonneg (div_nonneg (exp_nonneg _) hZ) hC,?_⟩
  intro t ht hT
  simp_rw [fourth_expansion]
  rw [integral_finset_sum (hf:=fun i _ => (pair_power_integrable ht (4-i.val) i.val).const_mul (coeff i))]
  simp_rw [integral_const_mul, moment_read ht,show ∀ (c m : ℝ), c*(exp (t*E)/Z*m) =
    (exp (t*E)/Z)*(c*m) by intros; ring]
  rw [←Finset.mul_sum]
  calc
    _ ≤ exp (t*E)/Z*(remainderConstant*t^2) :=
      mul_le_mul_of_nonneg_left (fourth_matrix_bound ht) (div_nonneg (exp_nonneg _) hZ)
    _ ≤ exp (T*E)/Z*(remainderConstant*t^2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (sq_nonneg _))) hZ)
      (mul_nonneg hC (sq_nonneg _))
    _ = _ := by ring

end UV.OpticalPairVolume
