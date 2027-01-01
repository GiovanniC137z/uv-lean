import UV.MatrixJacobi
import UV.LocalFinishStopping
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The determinant of a noncommuting transport. Right derivatives allow
survival jumps at atoms. No inverse along the path is postulated. -/
noncomputable section
namespace UV.EditionOrdered
open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem right_jacobi {A : ℝ → M} {x : ℝ} {B : M}
    (h : HasDerivWithinAt A (B * A x) (Ici x) x) :
    HasDerivWithinAt (fun v => (A v).det) ((A x).det * B.trace) (Ici x) x := by
  let D := fun T : M => T.det
  have hd : DifferentiableAt ℂ D (A x) := by
    unfold D
    simp only [Matrix.det_apply']
    fun_prop
  let V := B * A x
  have test : HasDerivAt (fun z : ℂ => A x + z • V) V 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const V).const_add (A x)
  have hf : HasFDerivAt D (fderiv ℂ D (A x)) (A x + (0:ℂ) • V) := by
    simpa using hd.hasFDerivAt
  have j := (hf.comp_hasDerivAt 0 test).unique (determinant_hasDerivAt test)
  simp only [zero_smul,add_zero,V,←Matrix.mul_assoc,trace_mul_cycle (A x).adjugate B (A x),
    mul_adjugate,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul] at j
  rw [←j]
  exact (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt x h

theorem det_flow (A B : ℝ → M) (g : ℝ → ℝ)
    (init : A 0 = 1) (hc : ContinuousOn A (Ici 0))
    (evol : ∀ x, 0 ≤ x → HasDerivWithinAt A (B x * A x) (Ici x) x)
    (tr : ∀ x, 0 ≤ x → (B x).trace = -(g x : ℂ))
    (gi : IntegrableOn g (Ioi 0)) (gm : Measurable g)
    (gr : ∀ x, 0 ≤ x → ContinuousWithinAt g (Ici x) x)
    {T : ℝ} (ht : 0 ≤ T) :
    (A T).det = (Real.exp (-(∫ x in (0:ℝ)..T, g x)) : ℂ) := by
  let G (v : ℝ) := ∫ x in (0:ℝ)..v, g x
  have hi (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable g volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (gi.mono_set Ioc_subset_Ioi_self)
  have cc : ContinuousOn G (Icc 0 T) := by
    have hiT : IntegrableOn g (uIcc 0 T) := by
      rw [uIcc_of_le ht,integrableOn_Icc_iff_integrableOn_Ioc]
      exact gi.mono_set Ioc_subset_Ioi_self
    simpa only [uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hiT
  let f (x : ℝ) := Real.exp (G x) • (A x).det
  have cf : ContinuousOn f (Icc 0 T) :=
    cc.rexp.smul (continuous_id.matrix_det.comp_continuousOn (hc.mono Icc_subset_Ici_self))
  have step (x) (hx : x ∈ Ico 0 T) : HasDerivWithinAt f 0 (Ici x) x := by
    have p : HasDerivWithinAt G (g x) (Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (hi x hx.1)
        gm.aestronglyMeasurable.stronglyMeasurableAtFilter ((gr x hx.1).mono Ioi_subset_Ici_self)
    have d := right_jacobi (evol x hx.1)
    rw [tr x hx.1] at d
    convert p.exp.smul d using 1
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  have h := constant_of_has_deriv_right_zero cf step T (right_mem_Icc.mpr ht)
  simp [f,init,G,Complex.real_smul] at h
  rw [Real.exp_neg,Complex.ofReal_inv, Complex.ofReal_exp]
  exact (eq_inv_of_mul_eq_one_right h)

theorem limit_det (A B : ℝ → M) (g : ℝ → ℝ)
    (init : A 0 = 1) (hc : ContinuousOn A (Ici 0))
    (evol : ∀ x, 0 ≤ x → HasDerivWithinAt A (B x * A x) (Ici x) x)
    (tr : ∀ x, 0 ≤ x → (B x).trace = -(g x : ℂ))
    (gi : IntegrableOn g (Ioi 0)) (gm : Measurable g)
    (gr : ∀ x, 0 ≤ x → ContinuousWithinAt g (Ici x) x)
    {L : M} (hl : Tendsto A atTop (𝓝 L)) :
    L.det = (Real.exp (-(∫ x in Ioi (0:ℝ), g x)) : ℂ) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 gi tendsto_id
  apply tendsto_nhds_unique (show Tendsto (fun t => (A t).det) atTop (𝓝 L.det) from
    (continuous_id.matrix_det.continuousAt.tendsto.comp hl))
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp h.neg)).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => (det_flow A B g init hc evol tr gi gm gr ht).symm)

end UV.EditionOrdered
