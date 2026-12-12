import UV.LocalFinishWinding

/-! Direct and iterated pieces of the transverse spin heat response.
We begin with the transverse four-dimensional trace written immediately
above the winding display. The Tonelli identity also covers w = 0. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real
open scoped ENNReal

def arc (a u : ℝ) := exp (-(a*(u*(1-u))))
def loop (a : ℝ) := ∫ u in (0:ℝ)..1,arc a u
def heatTrace (t X : ℝ) :=
  ((4*π*t)^2)⁻¹ * (4*t*(loop (t*X)-1)+2*t^2*X*loop (t*X))

theorem current_trace {t : ℝ} (ht : 0<t) (X : ℝ) :
    heatTrace t X = X/(2*π^2) * ∫ u in (0:ℝ)..1, u*(1-u)*arc (t*X) u := by
  let a := t*X
  let f := fun u : ℝ => (1-2*u)*arc a u
  let g := fun u : ℝ => u*(1-u)*arc a u
  have ca : Continuous (arc a) := by unfold arc; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hd (u : ℝ) : HasDerivAt f ((-2-a)*arc a u+4*a*g u) u := by
    let h := hasDerivAt_id' u
    have hh := ((h.const_mul 2).const_sub 1).mul
      (((h.mul (h.const_sub 1)).const_mul a).neg.exp)
    unfold f g arc
    convert hh using 1
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun u _ => hd u)
    (((continuous_const.mul ca).add (continuous_const.mul cg)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((continuous_const.mul ca).intervalIntegrable _ _)
      ((continuous_const.mul cg).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  have h0 : f 0=1 := by simp [f,arc]
  have h1 : f 1= -1 := by norm_num [f,arc]
  rw [h0,h1] at hi
  change (-2-a)*loop a + 4*a*(∫ u in (0:ℝ)..1,g u) = -1-1 at hi
  change ((4*π*t)^2)⁻¹*(4*t*(loop a-1)+2*t^2*X*loop a)=
    X/(2*π^2)*(∫ u in (0:ℝ)..1,g u)
  field_simp
  dsimp [a] at *
  linarith

def timeFactor (m L w t : ℝ) :=
  L/√(4*π)*t^(-(3:ℝ)/2)*exp (-(t*m^2)-L^2*w^2/(4*t))

/-- Divide the Hessian by X and include the circle factor and proper-time
density. The zero-winding divergence does not collapse to Bochner zero. -/
theorem wound_bubble (m L w X : ℝ) (hl : 0<L) (hx : 0<X) :
    (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (timeFactor m L w t * heatTrace t X / X)) =
    ENNReal.ofReal (L/(2*π^2*√(4*π))) *
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (u*(1-u)) *
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(-(3:ℝ)/2)*
          exp (-(t*(m^2+u*(1-u)*X))-L^2*w^2/(4*t))) := by
  let C := L/(2*π^2*√(4*π))
  let F := fun (u t : ℝ) => ENNReal.ofReal (u*(1-u)) * ENNReal.ofReal
    (t^(-(3:ℝ)/2)*exp (-(t*(m^2+u*(1-u)*X))-L^2*w^2/(4*t)))
  have mf : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  trans ENNReal.ofReal C * ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ t in Ioi (0:ℝ), F u t
  · rw [lintegral_lintegral_swap mf.aemeasurable,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let g := fun u : ℝ => u*(1-u)*arc (t*X) u
    have hi : IntegrableOn g (Ioo 0 1) := by
      have cg : Continuous g := by unfold g arc; fun_prop
      exact (cg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hn : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) (exp_pos _).le
    have ht' : 0<t := ht
    have htime : 0≤timeFactor m L w t := by unfold timeFactor; positivity
    have eq : timeFactor m L w t * heatTrace t X / X =
        timeFactor m L w t/(2*π^2) * ∫ u in Ioo (0:ℝ) 1,g u := by
      rw [current_trace ht',intervalIntegral.integral_of_le zero_le_one,
        ←setIntegral_congr_set Ioo_ae_eq_Ioc]
      unfold g
      field_simp
    rw [eq,ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi hn,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h0 := mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
    unfold F
    rw [←ENNReal.ofReal_mul h0,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (show 0≤C by unfold C; positivity)]
    congr 1
    unfold timeFactor g C arc
    rw [show -(t*(m^2+u*(1-u)*X))-L^2*w^2/(4*t) =
        (-(t*m^2)-L^2*w^2/(4*t)) + -(t*X*(u*(1-u))) by ring,exp_add]
    ring
  unfold F
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end UV.LocalLaws
