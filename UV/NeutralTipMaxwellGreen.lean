import UV.NeutralTipMaxwellSubordination
import UV.NeutralTipMaxwellImageBounds

/-! Integration of the spatial zero image in the Gaussian heat
representation, with the physical cubic torus volume normalization. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped RealInnerProductSpace
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

/-- The inverse-square change of variables computes the entire small-width
Gaussian tail, including the factor one-half from its Jacobian. -/
theorem reciprocal_heat_integral {A : ℝ} (hA : 0<A) :
    IntegrableOn (fun w : ℝ => exp (-A/w^2)/w^3) (Ioi 0) ∧
    (∫ w in Ioi (0:ℝ), exp (-A/w^2)/w^3)=(2*A)⁻¹ := by
  let g := fun y : ℝ => exp (-A*y)
  have hi : IntegrableOn g (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hA) 0
  have v : (∫ y in Ioi (0:ℝ), g y)=A⁻¹ := by
    rw [show (∫ y in Ioi (0:ℝ),g y)=_ from integral_exp_mul_Ioi (neg_lt_zero.mpr hA) 0]
    simp
  let F := fun w : ℝ => (|(-2:ℝ)| *w^((-2:ℝ)-1)) • g (w^(-2:ℝ))
  have eq (w : ℝ) (hw : 0<w) : F w=2*(exp (-A/w^2)/w^3) := by
    dsimp only [F,g]
    rw [show (-2:ℝ)-1= -(3:ℝ) by norm_num,rpow_neg hw.le,rpow_neg hw.le,rpow_two,show w^(3:ℝ)=w^(3:ℕ) from rpow_natCast w 3]
    norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),smul_eq_mul]
    rw [←div_eq_mul_inv (-A)]
    ring
  have hF := (integrableOn_Ioi_comp_rpow_iff g (show (-2:ℝ)≠0 by norm_num)).mpr hi
  have h2 : IntegrableOn (fun w => 2*(exp (-A/w^2)/w^3)) (Ioi 0) :=
    hF.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun w hw => eq w hw))
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ)≠0)) _).mp h2,?_⟩
  have raw := integral_comp_rpow_Ioi g (show (-2:ℝ)≠0 by norm_num)
  change (∫ w in Ioi (0:ℝ), F w)=_ at raw
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul,v] at raw
  rw [mul_inv]
  linarith

/-- The normalization V=(2π/d)³ gives the Euclidean zero-image kernel
1/(4π²(4r²+|x|²)) after integrating over all heat widths. -/
theorem flat_heat_value {d r : ℝ} (hd : 0<d) (hr : 0<r) (x : Spatial) :
    let V := (2*π/d)^3
    let F := fun w => exp (-(r^2/w^2))*flatHeat d w x
    IntegrableOn F (Ioi 0) ∧ (V*sqrt π)⁻¹*(∫ w in Ioi (0:ℝ), F w) =
      (4*π^2*((2*r)^2+‖x‖^2))⁻¹ := by
  intro V F
  let A := r^2+‖x‖^2/4
  have hA : 0<A := by dsimp [A]; positivity
  have eq (w : ℝ) : F w=(sqrt π/d)^3*(exp (-A/w^2)/w^3) := by
    dsimp only [F,flatHeat,A]
    rw [show -(r^2+‖x‖^2/4)/w^2 = -(r^2/w^2) + -(‖x‖^2)/(4*w^2) by ring,
      exp_add]
    ring
  obtain ⟨hi,v⟩ := reciprocal_heat_integral hA
  constructor
  · exact (hi.const_mul _).congr (ae_of_all _ (fun w => (eq w).symm))
  · simp_rw [eq]; rw [integral_const_mul,v]
    dsimp only [V,A]
    have rt := sq_sqrt pi_pos.le
    have root := (sqrt_pos.mpr pi_pos).ne'
    field_simp
    nlinarith [sq_sqrt pi_pos.le]

/-- The difference of the scalar torus kernel and its Euclidean zero image
is bounded uniformly in depth and in the displacement on the half-period
ball. Both the bounded-image and the large-heat parts use the same kernel. -/
theorem cubic_local_kernel {d : ℝ} (hd : 0<d) :
    let L := 2*π/d
    let V := L^3
    ∃ K : ℝ, 0≤K ∧ ∀ r : ℝ, 0<r → ∀ x : Spatial, ‖x‖≤L/2 →
      |scalarKernel (fun _ => d) V r x-(4*π^2*((2*r)^2+‖x‖^2))⁻¹|≤K := by
  intro L V
  have hL : 0<L := by dsimp only [L]; positivity
  have hV : 0<V := pow_pos hL _
  let coef := (V*sqrt π)⁻¹
  have coef0 : 0≤coef := by dsimp [coef]; positivity
  obtain ⟨Q,q0,small⟩ := small_heat_remainder hd
  obtain ⟨B,b0,large⟩ := large_heat_remainder hd
  let C := fun w : ℝ => if w≤1 then 1+Q*(exp (-(L^2/32)/w^2)/w^3)
    else B*exp (-(d^2/2)*w^2)+(sqrt π/d)^3/w^3
  have CI : IntegrableOn C (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),integrableOn_union]
    constructor
    · have sm := (reciprocal_heat_integral (show 0<L^2/32 by positivity)).1.mono_set
          (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun w h => h.1)
      apply ((integrableOn_const (μ := (volume : Measure ℝ)) (C := (1:ℝ)) (s := Ioc (0:ℝ) 1)
        (by simp)).add (sm.const_mul Q)).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with w h
      simp only [C,if_pos h.2,Pi.add_apply]
    · have ga := (integrable_exp_neg_mul_sq (show 0<d^2/2 by positivity)).integrableOn
          (s := Ioi (1:ℝ))
      have powi := integrableOn_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) zero_lt_one
      apply ((ga.const_mul B).add (powi.const_mul ((sqrt π/d)^3))).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with w h
      change B*exp (-(d^2/2)*w^2)+(sqrt π/d)^3*w^(-3:ℝ)=_
      dsimp only [C]
      rw [if_neg (not_le.mpr h),rpow_neg (zero_lt_one.trans h).le,
        show w^(3:ℝ)=w^(3:ℕ) from rpow_natCast w 3]
      ring
  have nonneg (w : ℝ) (hw : 0<w) : 0≤C w := by dsimp [C]; split <;> positivity
  refine ⟨coef*(∫ w in Ioi (0:ℝ),C w),mul_nonneg coef0
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono nonneg)),?_⟩
  intro r hr x hx
  let H := fun w => exp (-(r^2/w^2))*(∑' k, nonzeroHeatWave (fun _ => d) x w k)
  let F := fun w => exp (-(r^2/w^2))*flatHeat d w x
  let D := fun w => H w-F w
  have bound (w : ℝ) (hw : 0<w) : ‖D w‖≤C w := by
    dsimp only [D,H,F]; rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))))).trans
    by_cases h : w≤1
    · simp only [C,if_pos h]; exact small hw h x hx
    · simp only [C,if_neg h]; exact large (le_of_not_ge h) x
  have hm (k : OrderedHopWinding) : Measurable (fun w => nonzeroHeatWave (fun _ => d) x w k) := by
    by_cases hk : k=0
    · simp [nonzeroHeatWave,hk]
    · simp only [nonzeroHeatWave,if_neg hk]; fun_prop
  have waves : AEMeasurable (fun w => ∑' k, nonzeroHeatWave (fun _ => d) x w k) (volume.restrict (Ioi 0)) := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (f := fun I : Finset OrderedHopWinding =>
      fun w => ∑ k ∈ I, nonzeroHeatWave (fun _ => d) x w k)
    · intro I; exact (Finset.measurable_sum I (fun k _ => hm k)).aemeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with w hw
      exact (heat_wave_remove_constant hd hw x).summable.hasSum
  have meas : AEMeasurable D (volume.restrict (Ioi 0)) := by
    dsimp only [D,H,F,flatHeat]; fun_prop
  have DI : IntegrableOn D (Ioi 0) := CI.mono' meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono bound)
  obtain ⟨FI,fd⟩ := flat_heat_value hd hr x
  have HI : IntegrableOn H (Ioi 0) := (DI.add FI).congr (ae_of_all _ (fun w => by
    change H w-F w+F w=H w; ring))
  have main := scalar_heat_subordination hd (fun _ => le_rfl) hr hV x
  have first : scalarKernel (fun _ => d) V r x=coef*(∫ w in Ioi (0:ℝ),H w) := main
  have flat : coef*(∫ w in Ioi (0:ℝ),F w)=(4*π^2*((2*r)^2+‖x‖^2))⁻¹ := fd
  rw [first,←flat,←mul_sub,abs_mul,abs_of_nonneg coef0,←integral_sub HI FI]
  apply mul_le_mul_of_nonneg_left _ coef0
  exact (Real.norm_eq_abs _).symm ▸ norm_integral_le_of_norm_le CI
    ((ae_restrict_mem measurableSet_Ioi).mono bound)

end UV.NeutralTipMaxwell
