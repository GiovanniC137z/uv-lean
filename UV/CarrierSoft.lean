import UV.CarrierResponse

/-! The two harmonic readouts are squared separately. Rescale the internal carrier frequency and take the soft limit by an integrable Cauchy bound. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CarrierResponse
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g a Q : ℝ}



def damp (a t : ℝ) := exp (-a*t)^2
def bridge (a : ℝ) (ν : Measure ℝ) (Q : ℝ) :=
  damp a Q * (∫ ω, damp a (sqrt (Q^2+ω^2))*response ν ω/(Q^2+ω^2))/(2*π)
def shape (a : ℝ) (ν : Measure ℝ) (Q z : ℝ) :=
  damp a (sqrt (Q^2+(Q*z)^2))*response ν (Q*z)*(1+z^2)⁻¹

theorem damp_le (ha : 0<a) {t : ℝ} (ht : 0≤t) : ‖damp a t‖ ≤ 1 := by
  rw [damp,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha.le) ht))

theorem Above.bound (h : Above ν g) (ha : 0<a) (Q z : ℝ) :
    ‖shape a ν Q z‖ ≤ (ν.real univ*(2/g))*(1+z^2)⁻¹ := by
  rw [shape,norm_mul,Real.norm_of_nonneg (by positivity : 0≤(1+z^2)⁻¹),norm_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le ha (sqrt_nonneg _))).trans (h.chi_bound _)

theorem Above.shape_cont (h : Above ν g) (ha : 0<a) :
    Continuous (fun Q => ∫ z,shape a ν Q z) := by
  have hc := h.chi_continuous
  refine continuous_of_dominated ?_ (fun Q => Eventually.of_forall (h.bound ha Q))
    (integrable_inv_one_add_sq.const_mul (ν.real univ*(2/g))) ?_
  · intro Q; apply Continuous.aestronglyMeasurable; unfold shape damp
    fun_prop (disch := intro x; positivity)
  filter_upwards with z
  unfold shape damp
  fun_prop

theorem Above.bridge_integrable (h : Above ν g) (ha : 0<a) (hq : 0<Q) :
    Integrable (fun ω => damp a (sqrt (Q^2+ω^2))*response ν ω/(Q^2+ω^2)) := by
  have hc := h.chi_continuous
  apply (integrable_comp_mul_left_iff _ hq.ne').mp
  have hi : Integrable (shape a ν Q) := by
    apply (integrable_inv_one_add_sq.const_mul (ν.real univ*(2/g))).mono'
      _ (Eventually.of_forall (h.bound ha Q))
    apply Continuous.aestronglyMeasurable
    unfold shape damp
    fun_prop (disch := intro y; positivity)
  refine (hi.div_const (Q^2)).congr (Eventually.of_forall fun z => ?_)
  dsimp only [shape]
  rw [show Q^2+(Q*z)^2=Q^2*(1+z^2) by ring]
  field_simp

theorem rescale (a : ℝ) (ν : Measure ℝ) (hq : 0<Q) :
    Q * bridge a ν Q = damp a Q * (∫ z,shape a ν Q z)/(2*π) := by
  have h : (∫ z, shape a ν Q z) = Q^2 * (∫ z,
      damp a (sqrt (Q^2+(Q*z)^2))*response ν (Q*z)/(Q^2+(Q*z)^2)) := by
    rw [←integral_const_mul]
    congr 1
    funext z
    unfold shape
    rw [show Q^2+(Q*z)^2=Q^2*(1+z^2) by ring]
    field_simp
  rw [h,Measure.integral_comp_mul_left
    (fun ω => damp a (sqrt (Q^2+ω^2))*response ν ω/(Q^2+ω^2)),
    abs_of_pos (inv_pos.mpr hq),smul_eq_mul,bridge]
  field_simp

theorem Above.bridge_soft (h : Above ν g) (ha : 0<a) :
    Tendsto (fun Q => Q*bridge a ν Q) (𝓝[>] 0) (𝓝 (∫ x, x⁻¹ ∂ν)) := by
  have hd : Continuous (damp a) := by unfold damp; fun_prop
  have H := ((hd.mul (h.shape_cont ha)).div_const (2*π)).continuousAt (x:=0)
  have H0 : damp a 0 * (∫ z,shape a ν 0 z)/(2*π) = ∫ x,x⁻¹ ∂ν := by
    simp only [shape,damp,zero_mul,mul_zero,exp_zero,one_mul,sq,add_zero,
      Real.sqrt_zero,chi_zero]
    simp only [←sq,integral_const_mul,integral_univ_inv_one_add_sq]
    field_simp
  rw [← H0]
  exact (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((show ∀ᶠ Q in 𝓝[>] (0:ℝ), 0<Q from self_mem_nhdsWithin).mono fun _ hq => (rescale a ν hq).symm)

end UV.CarrierResponse
