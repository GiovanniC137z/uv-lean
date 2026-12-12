import Mathlib.Analysis.Convex.Integral
import UV.ContinueShellReturnVacuum
import UV.ContinueSewnFlagSchwinger

/-! Positive measures and algebraic reductions on the local comparison charts. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.LocalLaws

/-- Both arcs use the same ordered pair of velocities. Realization of the
two-state factor as a selected spin transition and its adjoint. -/
theorem shell_return {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → Ω → ℝ) (f : Ω → ℝ) (j : ℕ) :
    (∫⁻ y, ∫⁻ z, ENNReal.ofReal (p y z*q z y*
      ‖shellMarkedWord j (f y-f z) (fun _ => true)‖^2) ∂μ ∂μ) =
    ∫⁻ y, ∫⁻ z, ENNReal.ofReal (p y z*q z y*|sin ((f y-f z)/2)|^(2*j)) ∂μ ∂μ := by
  simp_rw [shell_mark_word_selected]

/-- Eliminate the pair excitation at an eigenvalue below threshold.
B is the pair energy shifted by z. R and K are left inverses on the
two indicated ranges, so no unbounded right inverse is required. -/
theorem pair_speed {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (B R : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] G) (Tstar : G →ₗ[ℝ] E)
    (Y : F →ₗ[ℝ] G) (Ystar : G →ₗ[ℝ] F) (K : G →ₗ[ℝ] G)
    (u : E) (x : F) (e L z r : ℝ)
    (hR : ∀ a, R (B a) = a)
    (hK : ∀ w, K (w+L^2 • T (R (Tstar w))) = w)
    (hp : B u + L^2 • Tstar (T u+e • Y x)=0)
    (hx : (z-r) • x=(e*L^2) • Ystar (T u+e • Y x)) :
    (z-r) • x=(e^2*L^2) • Ystar (K (Y x)) := by
  let w := T u+e • Y x
  have hb : u + L^2 • R (Tstar w) = 0 := by
    simpa only [w,map_add,hR,map_smul,map_zero] using congrArg R hp
  have hw : w + L^2 • T (R (Tstar w)) = e • Y x := by
    have ht := congrArg T hb
    rw [map_add,map_smul,map_zero] at ht
    dsimp [w] at *
    rw [add_right_comm,ht,zero_add]
  have he := hK w
  rw [hw,map_smul] at he
  change _=(e*L^2) • Ystar w at hx
  rw [hx,←he,map_smul,smul_smul,show e*L^2*e=e^2*L^2 by ring]

/-- Three-component spatial vectors in the equal-step Lorentz chart.
The cross product is written by its three minors. -/
theorem lorentz_area (y z : Fin 3 → ℝ) {L : ℝ} (h : 0<L) :
    ((L^2*(1-∑ i,y i*z i))^2 -
      L^2*(1-∑ i,y i^2)*(L^2*(1-∑ i,z i^2)))/L^4 =
    (∑ i,(z i-y i)^2) -
      ((y 1*z 2-y 2*z 1)^2+(y 2*z 0-y 0*z 2)^2+(y 0*z 1-y 1*z 0)^2) := by
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- The inclusive spectral measure has unit mass and the specified
first-moment budget. The tangent inequality is valid also at λ = 0. -/
theorem inclusive_port (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {X L C : ℝ} (hx : 0<X) (hl : 0<L) (hc : 0≤C)
    (pos : ∀ᵐ s ∂ν, 0≤s) (hi : Integrable (fun s => s) ν)
    (hm : (∫ s,s ∂ν) ≤ L^2*C*X) :
    1/((1+C)*X) ≤ (∫ s,1/(X+s/L^2) ∂ν) ∧
    (∫ s,1/(X+s/L^2) ∂ν) ≤ 1/X := by
  let a := (1+C)*X
  have ha : 0<a := by unfold a; positivity
  have cap : ∀ᵐ s ∂ν, 1/(X+s/L^2) ≤ 1/X := by
    filter_upwards [pos] with s hs
    exact one_div_le_one_div_of_le hx (le_add_of_nonneg_right (by positivity))
  have hf : Integrable (fun s => 1/(X+s/L^2)) ν := by
    apply (integrable_const (1/X)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [pos,cap] with s hs hs'
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨?_,by simpa using integral_mono_ae hf (integrable_const _) cap⟩
  have ht : (∫ s,(2*a-(X+s/L^2))/a^2 ∂ν) ≤ ∫ s,1/(X+s/L^2) ∂ν := by
    apply integral_mono_ae (((integrable_const _).sub
      ((integrable_const _).add (hi.div_const _))).div_const _) hf
    filter_upwards [pos] with s hs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [Pi.sub_apply,Pi.add_apply]
    nlinarith [sq_nonneg (a-(X+s/L^2))]
  apply le_trans _ ht
  have hsum : Integrable (fun s => X+s/L^2) ν := (integrable_const _).add (hi.div_const _)
  rw [integral_div,integral_sub (integrable_const _) hsum,
    integral_add (integrable_const _) (hi.div_const _),integral_div]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rw [show (1+C)*X=a from rfl,div_le_div_iff₀ ha (by positivity)]
  have hh : (∫ s,s ∂ν)/L^2 ≤ C*X := (div_le_iff₀ (by positivity)).mpr (by linarith)
  dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right hh ha.le]

/-- A positive convolution clock is specified by its Laplace semigroup
law. Jensen at time one proves the required growth inequality. -/
theorem clock_resolvent (μ : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)]
    (positive : ∀ t, 0≤t → ∀ᵐ s ∂μ t, 0≤s) (ψ : ℝ → ℝ)
    (lap : ∀ t, 0≤t → ∀ y, 0≤y →
      (∫ s,exp (-(y*s)) ∂μ t) = exp (-(t*ψ y)))
    {m x : ℝ} (hm : 0<m) (hx : 1≤x) :
    (∫ t in Ioi (0:ℝ), exp (-(m*t)) * ∫ s, exp (-(x*s)) ∂μ t) = 1/(m+ψ x) ∧
    1/(m+x*ψ 1) ≤ 1/(m+ψ x) := by
  have hx' : 0≤x := by linarith
  have cap (y : ℝ) (hy : 0≤y) : ∀ᵐ s ∂μ 1, exp (-(y*s)) ≤ 1 := by
    filter_upwards [positive 1 zero_le_one] with s hs
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy hs))
  have hi (y : ℝ) (hy : 0≤y) : Integrable (fun s => exp (-(y*s))) (μ 1) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [cap y hy] with s hs
    rwa [Real.norm_of_nonneg (exp_pos _).le]
  have hp : 0 ≤ ψ x := by
    have h := integral_mono_ae (hi x hx') (integrable_const _) (cap x hx')
    rw [lap 1 zero_le_one x hx'] at h
    simpa [Real.exp_le_one_iff] using h
  have hr : 0 < m+ψ x := by linarith
  have he : (fun t : ℝ => exp (-(t))^x) = fun t => exp (-(x*t)) := by
    funext t; rw [←exp_mul]; ring_nf
  have hJ := (convexOn_rpow hx).map_integral_le
    ((continuous_id.rpow_const (fun _ => Or.inr hx')).continuousOn)
    isClosed_Ici (Eventually.of_forall (fun s => (exp_pos (-(1*s))).le : ∀ s : ℝ,
      exp (-(1*s)) ∈ Ici (0:ℝ))) (hi 1 zero_le_one)
    (by simpa only [Function.comp_def,one_mul,he] using hi x hx')
  change (∫ s, exp (-(1*s)) ∂μ 1)^x ≤ ∫ s, exp (-(1*s))^x ∂μ 1 at hJ
  rw [lap 1 zero_le_one 1 zero_le_one] at hJ
  simp only [one_mul,he] at hJ
  rw [lap 1 zero_le_one x hx',one_mul,←exp_mul,exp_le_exp] at hJ
  refine ⟨?_,one_div_le_one_div_of_le hr (by linarith)⟩
  trans ∫ t in Ioi (0:ℝ), exp ((-(m+ψ x))*t)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [lap t (le_of_lt ht) x hx',←exp_add]; ring_nf
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr),mul_zero,exp_zero,neg_div_neg_eq]

private theorem line {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(a-1)*exp (-(r*t)))) =
      ENNReal.ofReal (Gamma a*r^(-a)) := by
  have hi : IntegrableOn (fun t : ℝ => t^(a-1)*exp (-(r*t))) (Ioi 0) := by
    simpa only [rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a-1) (b := r)
        (by linarith) le_rfl hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi,integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    one_div,inv_rpow hr.le,← rpow_neg hr.le,mul_comm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le

/-- One area feeds every heat factor. Tonelli permits divergent moments. -/
theorem joint_area {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} {L : ℝ} (hL : 0<L) (U : Ω → ℝ) (hu : Measurable U)
    (hp : ∀ᵐ ω ∂μ,0<U ω) (p : Fin N → ℝ) (pp : ∀ i,0<p i) :
    (∫⁻ t in SewnFlags.positiveDurations N,
      ENNReal.ofReal (∏ i,t i^(p i-1)) *
        ∫⁻ ω, ENNReal.ofReal (exp (-(L^2*U ω*∑ i,t i))) ∂μ) =
    ENNReal.ofReal (L^(-2 * ∑ i,p i) * ∏ i,Gamma (p i)) *
      ∫⁻ ω,ENNReal.ofReal (U ω^(-(∑ i,p i))) ∂μ := by
  let f := fun (t : Fin N → ℝ) (ω : Ω) =>
    ∏ i,ENNReal.ofReal (t i^(p i-1)*exp (-(L^2*U ω*t i)))
  have mf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    refine Finset.measurable_prod _ fun i _ => ?_
    exact Measurable.ennreal_ofReal (by fun_prop)
  trans ∫⁻ t in SewnFlags.positiveDurations N, ∫⁻ ω, f t ω ∂μ
  · apply lintegral_congr_ae
    have hs := SewnFlags.positiveDurations_measurable N
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro ω
    have hn (i) : 0≤t i^(p i-1) := rpow_nonneg (ht i).le _
    unfold f
    simp_rw [ENNReal.ofReal_mul (hn _)]
    rw [Finset.prod_mul_distrib,← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => exp_nonneg _),←exp_sum,
      Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [lintegral_lintegral_swap mf.aemeasurable,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hp] with ω hω
  have hr : 0<L^2*U ω := by positivity
  let g := fun i (s : ℝ) => ENNReal.ofReal (s^(p i-1)*exp (-(L^2*U ω*s)))
  have mg (i) : Measurable (g i) := by unfold g; fun_prop
  rw [SewnFlags.positiveDurations_measure,network_lintegral_fintype_prod _ g mg]
  unfold g
  simp_rw [line (pp _) hr]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
    (Gamma_pos_of_pos (pp i)).le (rpow_nonneg hr.le _)), Finset.prod_mul_distrib,
    ← rpow_sum_of_pos hr (fun i => -p i),Finset.sum_neg_distrib,
    Real.mul_rpow (by positivity) hω.le, ←Real.rpow_natCast_mul hL.le,
    ←ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun i _ => (Gamma_pos_of_pos (pp i)).le)))]
  norm_num
  congr 1
  ring


/-- Sewing a Maxwell port to the marked polarization. M includes the
two heat durations as functions of total time and fraction. -/
theorem shell_power (m : ℝ) (M : ℝ → ℝ → ℝ≥0∞) (hM : Measurable (Function.uncurry M)) :
    (∫⁻ X in Ioi (0:ℝ), ∫⁻ t in Ioi (0:ℝ), ∫⁻ u in Ioo (0:ℝ) 1,
      ENNReal.ofReal (exp (-(m^2*t))*(u*(1-u))/t) * M t u *
        ENNReal.ofReal (X*exp (-(t*(u*(1-u))*X)))) =
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-(m^2*t))/t^3) *
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1/(u*(1-u))) * M t u := by
  let f := fun X t u : ℝ => ENNReal.ofReal (exp (-(m^2*t))*(u*(1-u))/t) * M t u *
    ENNReal.ofReal (X*exp (-(t*(u*(1-u))*X)))
  have h₁ : Measurable (fun p : ℝ×ℝ => ∫⁻ u in Ioo (0:ℝ) 1,f p.1 p.2 u) := by
    apply Measurable.lintegral_prod_right' (f := fun q : (ℝ×ℝ)×ℝ => f q.1.1 q.1.2 q.2)
    unfold f
    apply Measurable.mul
    · exact Measurable.mul (by fun_prop) (hM.comp (measurable_fst.snd.prodMk measurable_snd))
    fun_prop
  rw [lintegral_lintegral_swap h₁.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h₂ : Measurable (fun p : ℝ×ℝ => f p.1 t p.2) := by
    unfold f
    apply Measurable.mul
    · exact Measurable.mul (by fun_prop) (hM.comp (measurable_const.prodMk measurable_snd))
    fun_prop
  rw [lintegral_lintegral_swap h₂.aemeasurable,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have ht' : 0<t := ht
  have hd : 0<u*(1-u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hi : IntegrableOn (fun X : ℝ => X*exp (-(t*(u*(1-u))*X))) (Ioi 0) := by
    have h := RelativeSoft.exp_monomial_integrable (mul_pos ht' hd) 1
    unfold RelativeSoft.expMonomial at h; simpa using h
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun X : ℝ => X*exp (-(t*(u*(1-u))*X))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact mul_nonneg hX.le (exp_pos _).le
  rw [lintegral_const_mul _ (by fun_prop),←ofReal_integral_eq_lintegral_ofReal hi hn,
    shell_maxwell_radial_integral ht' hu,mul_right_comm,←mul_assoc (ENNReal.ofReal (exp (-(m^2*t))/t^3)),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  have hu0 := hu.1
  have hu1 := sub_pos.mpr hu.2
  congr 2
  field_simp

end UV.LocalLaws
