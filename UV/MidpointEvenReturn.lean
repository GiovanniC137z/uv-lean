import UV.MagneticMidpointReturn
import UV.BoundaryPhaseReturn

/-! Quantitative small-time remainders for the two even preparations.
The node gives a fourth power in the density, not merely a vanishing
leading coefficient. -/
noncomputable section

open MeasureTheory Filter Real Set
open scoped ENNReal SchwartzMap Topology
namespace UV.RevisionBoundary

theorem even_schwartz_quadratic (f : 𝓢(ℝ,ℂ)) (he : ∀ x, f (-x) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x - f 0‖ ≤ C * |x|^2 := by
  let g := SchwartzMap.derivCLM ℂ f
  let C := SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℂ g)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hg : g 0 = 0 := by
    have h := (f.hasDerivAt (-(0:ℝ))).scomp 0 (hasDerivAt_id' (0:ℝ)).neg
    have h' : HasDerivAt (f : ℝ → ℂ) (-deriv (f : ℝ → ℂ) 0) 0 := by
      simpa [Function.comp_def,he] using h
    have h0 := h'.unique (f.hasDerivAt 0)
    change deriv (f : ℝ → ℂ) 0 = 0
    linear_combination - h0 / 2
  have hb (x : ℝ) : ‖g x‖ ≤ C * ‖x‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := g) (fun y _ => (g.hasDerivAt y).differentiableAt)
      (fun y _ => (SchwartzMap.derivCLM ℂ g).norm_le_seminorm ℝ y)
      (mem_univ (0:ℝ)) (mem_univ x)
    simpa only [hg,sub_zero] using h
  refine ⟨C,hC,fun x => ?_⟩
  have h := (convex_closedBall (0:ℝ) ‖x‖).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := C*‖x‖) (fun y _ => (f.hasDerivAt y).differentiableAt)
    (fun y hy => (hb y).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall] using hy) hC))
    (Metric.mem_closedBall_self (norm_nonneg x)) (show x ∈ Metric.closedBall (0:ℝ) ‖x‖ by simp)
  simpa only [sub_zero,Real.norm_eq_abs,mul_assoc,sq] using h

private def gaussian (y : ℝ) := exp (-(y^2))

private theorem gaussian_poly (n : ℕ) : Integrable fun y => |y|^n * gaussian y := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := (n:ℝ))
    (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)).norm
  simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_mul,abs_pow,abs_of_pos (exp_pos _),
    gaussian,neg_mul,one_mul] using h

private theorem midpoint_rescale (f : 𝓢(ℝ,ℂ)) {t : ℝ} (ht : 0<t) :
    midpointReturn (volume.withDensity (bornDensity f)) t =
      (∫ z : ℝ, ‖f (√t * z)‖^2 * gaussian z) / (2*π*√t) := by
  rw [midpoint_return_value _ ht,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (bornDensity f) by unfold bornDensity; fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [bornDensity,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  let g (y : ℝ) := ‖f y‖ ^ 2 * exp (-(y^2)/t)
  have hr : 0 < √t := sqrt_pos.mpr ht
  have sc : (∫ z, g (√t*z)) = (√t)⁻¹ * ∫ y, g y := by
    simpa only [abs_of_pos (inv_pos.mpr hr),smul_eq_mul] using Measure.integral_comp_mul_left g (√t)
  have eq (z : ℝ) : ‖f (√t*z)‖^2 * gaussian z = g (√t*z) := by
    unfold gaussian g
    rw [mul_pow,sq_sqrt ht.le]
    congr 2
    field_simp
  simp_rw [eq]
  rw [sc]
  change 1/(2*π*t) * (∫ y, g y) = _
  field_simp
  rw [sq_sqrt ht.le,mul_comm]

private theorem remainder (f : 𝓢(ℝ,ℂ)) (n : ℕ) (K : ℝ)
    (hk : ∀ y, |‖f y‖^2 - ‖f 0‖^2| ≤ K * |y|^(n+1)) :
    ∃ C : ℝ, ∀ t : ℝ, 0<t →
    |midpointReturn (volume.withDensity (bornDensity f)) t - ‖f 0‖^2 / (2*√(π*t))| ≤
      C * (√t)^n := by
  let w := fun z => |z|^(n+1) * gaussian z
  have hg : Integrable gaussian := by simpa using gaussian_poly 0
  have hi : (∫ z, gaussian z) = √π := by simpa [gaussian] using integral_gaussian 1
  refine ⟨K * (∫ z, w z) / (2*π),fun t ht => ?_⟩
  let g (z : ℝ) := (‖f (√t*z)‖^2 - ‖f 0‖^2) * gaussian z
  have hp := Real.sqrt_pos.mpr ht
  have c : ‖f 0‖^2 / (2*√(π*t)) = (∫ z : ℝ, ‖f 0‖^2 * gaussian z) / (2*π*√t) := by
    rw [integral_const_mul,hi,Real.sqrt_mul pi_pos.le]
    field_simp
    rw [sq_sqrt pi_pos.le]
  have gmajor (z : ℝ) : ‖g z‖ ≤ K*(√t)^(n+1) * w z := by
    dsimp only [g,w]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < gaussian z from exp_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_right (hk _) (exp_pos _).le)
    rw [abs_mul,abs_of_pos hp,mul_pow]
    exact le_of_eq (by unfold gaussian; ring)
  have kint := (gaussian_poly (n+1)).const_mul (K*(√t)^(n+1))
  have gi : Integrable g := kint.mono'
    ((show Continuous g by unfold g gaussian; fun_prop).aestronglyMeasurable) (ae_of_all _ gmajor)
  have hconst := hg.const_mul (‖f 0‖^2)
  have hf : Integrable (fun z : ℝ => ‖f (√t*z)‖^2 * gaussian z) := by
    exact (gi.add hconst).congr (ae_of_all _ (fun z => by dsimp [g]; ring))
  have h := norm_integral_le_of_norm_le kint (ae_of_all _ gmajor)
  change ‖∫ z, g z‖ ≤ ∫ z, K*(√t)^(n+1) * w z at h
  rw [integral_const_mul,Real.norm_eq_abs] at h
  rw [midpoint_rescale f ht,c,← sub_div,← integral_sub hf hconst,abs_div,abs_of_pos (by positivity : 0<2*π*√t)]
  simp_rw [← sub_mul]
  exact (div_le_div_of_nonneg_right h (by positivity : 0≤2*π*√t)).trans_eq (by
    rw [pow_succ]; field_simp)

theorem even_midpoint_asymptotic (f : 𝓢(ℝ,ℂ)) (he : ∀ x, f (-x) = f x) :
    ∃ C : ℝ, ∀ t : ℝ, 0<t →
    |midpointReturn (volume.withDensity (bornDensity f)) t - ‖f 0‖^2 / (2*√(π*t))| ≤ C * √t := by
  obtain ⟨B,_,hb⟩ := even_schwartz_quadratic f he
  let K := SchwartzMap.seminorm ℝ 0 0 f
  suffices h : ∀ y, |‖f y‖^2 - ‖f 0‖^2| ≤ (B*(K+K)) * |y|^2 by
    simpa using remainder f 1 _ h
  intro y
  have hn : |‖f y‖ - ‖f 0‖| ≤ ‖f y - f 0‖ := abs_norm_sub_norm_le _ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (K+K)*(B*|y|^2) := mul_le_mul
      (add_le_add (f.norm_le_seminorm ℝ y) (f.norm_le_seminorm ℝ 0)) (hn.trans (hb y))
        (abs_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          (add_le_add (f.norm_le_seminorm ℝ y) (f.norm_le_seminorm ℝ 0)))
    _ = _ := by ring

theorem even_midpoint_node (f : 𝓢(ℝ,ℂ)) (he : ∀ x, f (-x) = f x) (hz : f 0 = 0) :
    ∃ C : ℝ, ∀ t : ℝ, 0<t →
    |midpointReturn (volume.withDensity (bornDensity f)) t| ≤ C * t^(3/2:ℝ) := by
  obtain ⟨B,_,hb⟩ := even_schwartz_quadratic f he
  obtain ⟨C,hC⟩ := remainder f 3 (B^2) (fun y => by
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _)]
    have h := hb y
    rw [hz,sub_zero] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring))
  refine ⟨C,fun t ht => ?_⟩
  have hw : (√t)^3=t^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht.le]
    norm_num
  simpa [hz,hw] using hC t ht

end UV.RevisionBoundary
