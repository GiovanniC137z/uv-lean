import UV.ChargedEulerSurvival
import UV.ExpandedRadialOperatorForcingEnergy

/-! Uniform heat smoothing from the one-dimensional energy identity.
The point evaluation bound uses the continuous Green representative. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.ExpandedSpectralHeat
open private UV.ExpandedRadialOperator.continuousForcing_energy_data from UV.ExpandedRadialOperatorForcingEnergy

theorem trace_inequality {u g F : ℝ → ℝ}
    (cu : Continuous u) (hu : u 0=0) (cg : ContinuousOn g (Ioo 0 1))
    (du : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hF : Integrable F radialMeasure) (hg : ∀ x, g x ^ 2 ≤ F x)
    {t r : ℝ} (ht : 0<t) (hr : r ∈ Ioc 0 1) :
    √t * u r ^ 2 ≤ (∫ x, u x ^ 2 ∂radialMeasure) + t*(∫ x, F x ∂radialMeasure) := by
  let D := fun x => √t * (2*u x*g x)
  let M := fun x => u x ^ 2 + t*F x
  have im : Integrable M radialMeasure :=
    ((cu.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).add (hF.const_mul t)
  have hD (x : ℝ) : |D x| ≤ M x := by
    have hh := mul_le_mul_of_nonneg_left (hg x) ht.le
    have hs : (√t)^2*g x^2 = t*g x^2 := by rw [sq_sqrt ht.le]
    unfold D M
    exact abs_le.mpr ⟨by nlinarith only [hh,hs,sq_nonneg (u x+√t*g x)],
      by nlinarith only [hh,hs,sq_nonneg (u x-√t*g x)]⟩
  have ider : IntegrableOn D (Ioo 0 1) := by
    rw [UV.ContinueCollarHSIdentity.radial_measure_eq_open] at im
    have hc : ContinuousOn D (Ioo 0 1) :=
      continuousOn_const.mul ((continuousOn_const.mul cu.continuousOn).mul cg)
    exact im.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hD x)
  have hsub : Ioo (0:ℝ) r ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hr.2
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
    (show ContinuousOn (fun x => √t * u x ^ 2) (Icc 0 r) from
      (continuous_const.mul (cu.pow 2)).continuousOn)
    (fun x hx => show HasDerivAt _ (D x) x from by
      convert ((du x (hsub hx)).pow 2).const_mul (√t) using 1
      norm_num [D])
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr (ider.mono_set hsub))
  rw [intervalIntegral.integral_of_le hr.1.le,integral_Ioc_eq_integral_Ioo,hu,
    zero_pow (by decide : 2≠0),mul_zero,sub_zero] at hz
  have mm : IntegrableOn M (Ioo 0 1) := by
    rw [UV.ContinueCollarHSIdentity.radial_measure_eq_open] at im; exact im
  calc
    _ = ∫ x in Ioo (0:ℝ) r, D x := hz.symm
    _ ≤ ∫ x in Ioo (0:ℝ) r, M x := integral_mono (ider.mono_set hsub)
      (mm.mono_set hsub) fun x => (le_abs_self _).trans (hD x)
    _ ≤ ∫ x in Ioo (0:ℝ) 1, M x := setIntegral_mono_set mm
      (.of_forall fun x => (abs_nonneg _).trans (hD x)) (Eventually.of_forall hsub)
    _ = _ := by
      rw [←UV.ContinueCollarHSIdentity.radial_measure_eq_open]
      unfold M
      rw [integral_add _ (hF.const_mul t),integral_const_mul]
      exact (cu.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self


theorem square_integral (v : RealRadialL2) :
    (∫ x, (v x)^2 ∂radialMeasure) = ‖v‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [sq]

theorem point_evaluation {c t r : ℝ} (hc : 0<c) (ht : 0<t) (hr : r∈Ioc 0 1)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let v := regularRadial f hf
    let u := greenOperator hc v
    √t*(greenResponse c v r)^2 ≤ ‖u‖^2 + t*⟪v,u⟫ := by
  intro v u
  let a := greenResponse c v
  let g := greenGradient c f
  let F := fun x => g x ^ 2 + potential (3*c) x * a x^2
  have eqn := fun x (hx : x∈Ioo (0:ℝ) 1) => greenResponse_differential_equation hc f hf hx
  have hs := trace_inequality (greenResponse_continuous hc v) (greenResponse_dirichlet c v).1
    (g:=g) (fun x hx => (eqn x hx).2.continuousAt.continuousWithinAt)
    (fun x hx => (eqn x hx).1) (F:=F) (UV.ExpandedRadialOperator.continuousForcing_energy_data hc f hf).1
    (fun x => le_add_of_nonneg_right
      (mul_nonneg (UV.RadialHeatOrder.charged_potential_nonnegative _ _) (sq_nonneg _))) ht hr
  have ha : (∫ x, a x ^ 2 ∂radialMeasure) = ‖u‖^2 := by
    rw [←square_integral]
    exact integral_congr_ae ((greenOperator_coe hc v).mono fun _ hx => congrArg (·^2) hx.symm)
  have hF : (∫ x, F x ∂radialMeasure) = ⟪v,u⟫ := by
    rw [show (∫ x, F x ∂radialMeasure) = _ from (UV.ExpandedRadialOperator.continuousForcing_energy_data hc f hf).2,
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [regularRadial_coe f hf,greenOperator_coe hc v] with x hx hu
    change a x * f x = ⟪regularRadial f hf x, greenOperator hc v x⟫
    rw [hx,hu]
    simp [a,greenResponse]
  exact hs.trans_eq (congrArg₂ (·+·) ha (congrArg (t*·) hF))

end UV.ChargedSurvival
