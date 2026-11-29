import UV.ChargedWeightedTrace
import UV.ChargedSpectralHeat

/-! Multiplication by the square root of the determinant after positive-time
Friedrichs heat. The weighted map is constructed on the full complex radial
space for each fixed nonzero signed angular charge. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode UV.ResumeCollarSpectral
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2 radial_l2_norm_sq_integral)
open scoped InnerProductSpace Topology
namespace UV.ChargedBridge

private theorem weighted_vector (f : RadialL2) (u F : ℝ → ℝ) (hm : Measurable F)
    (hF : ∀ r, 0 ≤ F r) (hu : ∀ᵐ r ∂radialMeasure, ‖f r‖^2 = u r^2)
    (hi : IntegrableOn (fun r => F r*u r^2) (Ioc 0 1)) :
    ∃ w : RadialL2, (∀ᵐ r ∂radialMeasure, w r = (sqrt (F r) : ℂ)*f r) ∧
      ‖w‖^2 = ∫ r in Ioc (0:ℝ) 1, F r*u r^2 := by
  let g := fun r => (sqrt (F r) : ℂ)*f r
  have hg : AEStronglyMeasurable g radialMeasure :=
    ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hm)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  have hsq : (fun r => ‖g r‖^2) =ᵐ[radialMeasure] (fun r => F r*u r^2) := by
    filter_upwards [hu] with r hr
    simp only [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hF _),hr]
  have hmem := (memLp_two_iff_integrable_sq_norm hg).mpr (hi.congr hsq.symm)
  refine ⟨hmem.toLp g,hmem.coeFn_toLp,?_⟩
  rw [radial_l2_norm_sq_integral]
  exact integral_congr_ae ((hmem.coeFn_toLp.fun_comp (fun z : ℂ => ‖z‖^2)).trans hsq)

theorem charged_weighted_heat (J : AngularCharge) (b : ChargedBasis J)
    (B : HilbertBasis b.index ℂ RadialL2) (hB : ∀ i, B i = radialComplexLift (b.basis i))
    {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) (hm : Measurable F) (hF : ∀ r, 0 ≤ F r)
    (hub : ∀ r ∈ Ioc 0 1, F r ≤ exp (logWeight a r))
    {t : ℝ} (ht : 0 < t) :
    ∃ T A : RadialL2 →L[ℂ] RadialL2,
      (∀ x i, B.repr (T x) i = (exp (-t*b.energy i) : ℂ)*B.repr x i) ∧
      Function.Injective T ∧ (∀ x, ∀ᵐ r ∂radialMeasure, A x r = (sqrt (F r) : ℂ)*T x r) ∧
      (∀ i, ‖A (B i)‖^2 = exp (-2*t*b.energy i)*weightedMode b F i) ∧
      Summable (fun i => ‖A (B i)‖^2) ∧
      ((∀ᵐ r ∂radialMeasure, 0 < F r) → Function.Injective A) := by
  classical
  obtain ⟨T,hT,hact,hinj⟩ := charged_spectral_heat J b B ht
  obtain ⟨hI,hs,_⟩ := charged_weighted_trace J b ha F hm hF hub
  have hu (i : b.index) : ∀ᵐ r ∂radialMeasure, ‖B i r‖^2 = b.u i r^2 := by
    rw [hB]
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (b.basis i),b.represents i] with r hr hd
    change radialComplexLift (b.basis i) r = ((b.basis i r : ℝ) : ℂ) at hr
    rw [hr,hd,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  choose w hw hN using fun i => weighted_vector (B i) (b.u i) F hm hF (hu i) (hI i)
  let c := fun i => (exp (-t*b.energy i) : ℂ)
  let v := fun i => c i • w i
  have hv (i) : ‖v i‖^2 = exp (-2*t*b.energy i)*weightedMode b F i := by
    rw [show v i = c i • w i from rfl,norm_smul,mul_pow,hN]
    simp only [c,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,←exp_nat_mul,weightedMode]
    congr 2
    ring
  have hcol (i) : ∀ᵐ r ∂radialMeasure,v i r = (sqrt (F r) : ℂ)*T (B i) r := by
    rw [hT i]
    filter_upwards [Lp.coeFn_smul (c i) (w i),Lp.coeFn_smul (c i) (B i),hw i] with r h1 h2 h3
    change (c i • w i) r = _ * (c i • B i) r
    rw [h1,h2,Pi.smul_apply,Pi.smul_apply,h3,smul_eq_mul,smul_eq_mul]; ring
  have hS : Summable (fun i => ‖v i‖^2) := by simpa only [hv] using hs t ht
  obtain ⟨A,hA,hAv,_⟩ := weighted_operator_from_columns B T (fun r => (sqrt (F r) : ℂ)) v hcol hS
  refine ⟨T,A,hact,hinj,hA,fun i => (congrArg (fun z : RadialL2 => ‖z‖^2) (hAv i)).trans (hv i),
    by simpa only [hAv] using hS,?_⟩
  intro hpos x y hxy
  apply hinj
  apply Lp.ext
  filter_upwards [hA x,hA y,hpos] with r hx hy hp
  exact mul_left_cancel₀ (show (sqrt (F r) : ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr hp).ne')
    (hx.symm.trans ((congrArg (fun z : RadialL2 => z r) hxy).trans hy))

end UV.ChargedBridge
