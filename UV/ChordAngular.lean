import UV.ContinueHeatMaxwellPolar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An angular bound for differentiated Wilson chords. On the unit ball
a rotated product of four Cauchy kernels dominates the angular integrand.
One coordinate has variable width. No estimate on a marginal density
or omission of low frequencies is needed. -/
noncomputable section
namespace UV.HeatMaxwell
open MeasureTheory Set Metric Real Filter
open scoped RealInnerProductSpace Topology

private def cauchy (t : ℝ) (x : ScalarMomentum) : ℝ :=
  (1 + ((1+t)*x 1)^2)⁻¹ * (1+(x 0)^2)⁻¹ * (1+(x 2)^2)⁻¹ * (1+(x 3)^2)⁻¹

private theorem cauchy_volume {t : ℝ} (ht : 0≤t) :
    (∫ x, cauchy t x) = π^4/(1+t) := by
  let f : Fin 4 → ℝ → ℝ := fun i z =>
    if i=1 then (1 + ((1+t)*z)^2)⁻¹ else (1+z^2)⁻¹
  have hp := (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin 4)).measurableEmbedding
    (fun x : Fin 4 → ℝ => ∏ i, f i (x i))
  have he : cauchy t = (fun x : ScalarMomentum => ∏ i, f i (x i)) := by
    funext x
    simp [f,cauchy,Fin.prod_univ_four,show (2:Fin 4)≠1 by decide, show (3:Fin 4)≠1 by decide]
    ring_nf
    simp
  change (∫ x : ScalarMomentum, ∏ i, f i (x i)) = ∫ x : Fin 4 → ℝ, ∏ i, f i (x i) at hp
  rw [he,hp]
  change (∫ x : Fin 4 → ℝ, ∏ i, f i (x i) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_prod f,Fin.prod_univ_four]
  have hh : (∫ z : ℝ, (1 + ((1+t)*z)^2)⁻¹) = (1+t)⁻¹ * π := by
    let g := fun z : ℝ => (1+z^2)⁻¹
    change (∫ z : ℝ, g ((1+t)*z)) = _
    rw [Measure.integral_comp_mul_left g,abs_of_pos (by positivity : 0 < (1+t)⁻¹),smul_eq_mul,
      show (∫ z, g z) = π from integral_univ_inv_one_add_sq]
  simp [f,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠1 by decide,hh,integral_univ_inv_one_add_sq]
  ring

private theorem align (k : ScalarMomentum) :
    ∃ U : ScalarMomentum ≃ₗᵢ[ℝ] ScalarMomentum, ∀ x, ⟪k,x⟫ = ‖k‖*(U x) 1 := by
  let a : ScalarMomentum := EuclideanSpace.single 1 1
  have ha : ‖a‖=1 := by simp [a,EuclideanSpace.norm_single]
  let U := (ℝ ∙ (k-‖k‖ • a))ᗮ.reflection
  have h : U k = ‖k‖ • a := Submodule.reflection_sub (by rw [norm_smul,ha,Real.norm_of_nonneg (norm_nonneg _),mul_one])
  refine ⟨U,fun x => ?_⟩
  rw [← U.inner_map_map k x,h,real_inner_smul_left]
  simp [a,EuclideanSpace.inner_single_left]

def chordAngle (s : ℝ) (k : ScalarMomentum) (n : HeatUnitSphere) : ℝ :=
  1/(1+|⟪k,n.val⟫| * s)^2

private theorem angular_point {s r : ℝ} (hs : 0≤s) (hr : r∈Ioc (0:ℝ) 1) (k : ScalarMomentum)
    (U : ScalarMomentum ≃ₗᵢ[ℝ] ScalarMomentum) (hu : ∀ x, ⟪k,x⟫ = ‖k‖*(U x) 1)
    (n : HeatUnitSphere) : chordAngle s k n / 16 ≤ cauchy (s*‖k‖) (U (r • n.val)) := by
  have hn (i : Fin 4) : |U n.val i| ≤ 1 :=
    (PiLp.norm_apply_le (U n.val) i).trans_eq
      ((U.norm_map n.val).trans (mem_sphere_zero_iff_norm.mp n.property))
  have ha : 0<r := hr.1
  have hv (i : Fin 4) : 1/2 ≤ (1+(r*U n.val i)^2)⁻¹ := by
    rw [one_div]
    apply inv_anti₀ (by positivity)
    have h : |r*U n.val i| ≤ 1 := by
      rw [abs_mul,abs_of_pos ha]; exact mul_le_one₀ hr.2 (abs_nonneg _) (hn i)
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs (r*U n.val i)]
  let t := s*‖k‖
  have ht : 0≤t := by unfold t; positivity
  let z := |U n.val 1|
  have hz : 0≤z := abs_nonneg _
  have hz' : z≤1 := hn 1
  have h : |(1+t)*(r*U n.val 1)| ≤ 1+t*z := by
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg (by positivity : 0≤1+t)]
    change (1+t)*(r*z)≤_
    nlinarith [mul_le_of_le_one_left hz hr.2,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz hr.2) ht]
  have hc : 1/(1+t*z)^2/2 ≤ (1+((1+t)*(r*U n.val 1))^2)⁻¹ := by
    rw [div_div,one_div]
    apply inv_anti₀ (by positivity)
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs ((1+t)*(r*U n.val 1)),
      mul_nonneg ht hz]
  rw [cauchy,map_smul]
  simp only [PiLp.smul_apply,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 1/2))
      (by norm_num : (0:ℝ) ≤ 1/2)) (by norm_num : (0:ℝ) ≤ 1/2) |>.trans
        (mul_le_mul (mul_le_mul (mul_le_mul le_rfl (hv 0) (by norm_num) (by positivity))
          (hv 2) (by norm_num) (by positivity)) (hv 3) (by norm_num) (by positivity)))
  rw [chordAngle,hu,abs_mul,abs_norm]
  exact le_of_eq (by unfold t z; ring)

/-- The full Haar integral on the unit three-sphere. The constant is
independent of momentum, radius, and the choice of the unit direction. -/
theorem chord_angular_bound (k : ScalarMomentum) {s : ℝ} (hs : 0≤s) :
    let μ := (volume : Measure ScalarMomentum).toSphere
    Integrable (chordAngle s k) μ ∧
    (∫ n, chordAngle s k n ∂μ) ≤ 64*π^4/(1+s*‖k‖) := by
  let μ := (volume : Measure ScalarMomentum).toSphere
  have ia : Integrable (chordAngle s k) μ := by
    have ca : Continuous (chordAngle s k) := by
      unfold chordAngle
      exact continuous_const.div (by fun_prop) (by intro; positivity)
    exact ca.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨ia,?_⟩
  obtain ⟨U,hu⟩ := align k
  let t := s*‖k‖
  have ht : 0≤t := by unfold t; positivity
  let G := fun x => cauchy t (U x)
  have hg : (∫ x,G x) = π^4/(1+t) :=
    (U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (cauchy t)).trans
      (cauchy_volume ht)
  have ig : Integrable G := Integrable.of_integral_ne_zero (by rw [hg]; positivity)
  let B := fun r : ℝ => r^3 * ∫ n : HeatUnitSphere, G (r • n.val) ∂μ
  have vb : (∫ r in Ioi (0:ℝ), B r) = π^4/(1+t) := (heat_polar_chart ig).symm.trans hg
  have ib : IntegrableOn B (Ioi (0:ℝ)) := Integrable.of_integral_ne_zero (by rw [vb]; positivity)
  have sb : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have nn : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ B r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply mul_nonneg (pow_nonneg (le_of_lt hr) _)
    exact integral_nonneg (fun n => by unfold G cauchy; positivity)
  let A := ∫ n, chordAngle s k n ∂μ
  have p : ∫ r in Ioc (0:ℝ) 1, r^3 * (A/16) ≤ π^4/(1+t) := by
    refine le_trans ?_ ((setIntegral_mono_set ib nn (Eventually.of_forall (fun _ h => sb h))).trans_eq vb)
    have i : IntegrableOn (fun r : ℝ => r^3 * (A/16)) (Ioc 0 1) :=
      (show Continuous (fun r : ℝ => r^3 * (A/16)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine setIntegral_mono_on i (ib.mono_set sb) measurableSet_Ioc (fun r hr => ?_)
    have cn : Continuous (fun n : HeatUnitSphere => G (r • n.val)) := by unfold G cauchy; fun_prop (disch := intro; positivity)
    have ic : Integrable (fun n : HeatUnitSphere => G (r • n.val)) μ :=
      cn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1.le _)
    unfold A
    rw [←integral_div]
    exact integral_mono (ia.div_const 16) ic (angular_point hs hr k U hu)
  rw [integral_mul_const,←intervalIntegral.integral_of_le zero_le_one,integral_pow] at p
  norm_num at p
  change A ≤ 64*π^4/(1+t)
  rw [mul_div_assoc]
  linarith
end UV.HeatMaxwell
