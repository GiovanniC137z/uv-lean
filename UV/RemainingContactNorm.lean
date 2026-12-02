import UV.GeneralContact
import UV.RadialRankOneNorm
import UV.RemainingRadialIntegral
import UV.OperatorComponentIntegrability
import UV.RemainingContactExample
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The exact Euclidean operator norm of the radial contact tensor.

The norm below is the norm of the actual operator on Euclidean four-space,
not the entrywise matrix norm. Nonnegative integrals retain infinite values.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace UV

def radialContactOperator (e : ℝ) (h₁ h₂ : ℝ → ℝ) (k : DiracMomentum) :
    DiracMomentum →L[ℝ] DiracMomentum :=
  radialRankOneOperator (8 * e^2 * h₁ (‖k‖^2)) (16 * e^2 * h₂ (‖k‖^2)) k

def contactNormProfile (h₁ h₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  max |h₁ u| |h₁ u + 2*u*h₂ u|

theorem contactNormProfile_nonneg (h₁ h₂ : ℝ → ℝ) (u : ℝ) :
    0 ≤ contactNormProfile h₁ h₂ u := (abs_nonneg _).trans (le_max_left _ _)

theorem radialContactOperator_norm (e : ℝ) (h₁ h₂ : ℝ → ℝ) (k : DiracMomentum) :
    ‖radialContactOperator e h₁ h₂ k‖ = 8 * e^2 * contactNormProfile h₁ h₂ (‖k‖^2) := by
  rw [radialContactOperator, radialRankOneOperator_norm]
  have hf : 8*e^2*h₁ (‖k‖^2) + 16*e^2*h₂ (‖k‖^2)*‖k‖^2 =
      8*e^2*(h₁ (‖k‖^2) + 2*‖k‖^2*h₂ (‖k‖^2)) := by ring
  rw [hf]
  simp only [abs_mul, abs_of_nonneg (sq_nonneg e), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 8*e^2)]
  rfl

theorem radialContactOperator_actual_hessian {h h₁ h₂ : ℝ → ℝ} {u₀ : ℝ}
    (hh : ∀ u, u₀ < u → HasDerivAt h (h₁ u) u)
    (hh₁ : ∀ u, u₀ < u → HasDerivAt h₁ (h₂ u) u)
    (e : ℝ) (k : DiracMomentum) (hk : u₀ < ‖k‖^2) (i j : Fin 4) :
    (radialContactOperator e h₁ h₂ k (EuclideanSpace.single j 1)) i =
      generalContactDifference h e k i j := by
  rw [generalContactDifference_explicit hh hh₁ e k hk]
  simp [radialContactOperator, radialRankOneOperator_apply, PiLp.add_apply,
    PiLp.smul_apply, EuclideanSpace.single_apply, EuclideanSpace.inner_single_right]
  ring

theorem contactNormProfile_continuousOn {h₁ h₂ : ℝ → ℝ} {s : Set ℝ}
    (hh₁ : ContinuousOn h₁ s) (hh₂ : ContinuousOn h₂ s) :
    ContinuousOn (contactNormProfile h₁ h₂) s :=
  continuous_max.comp_continuousOn
    (hh₁.abs.prodMk (hh₁.add ((continuousOn_const.mul continuousOn_id).mul hh₂)).abs)

/-- The literal Fourier-normalized contact norm identity. Both sides are
nonnegative extended integrals, so this includes divergent profiles and zero
charge without ever using a totalized real integral. -/
theorem radialContactOperator_norm_test (e : ℝ) (h₁ h₂ : ℝ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hh₁ : ContinuousOn h₁ (Ioi (R^2)))
    (hh₂ : ContinuousOn h₂ (Ioi (R^2))) :
    ENNReal.ofReal ((2*Real.pi)^(-4 : ℤ)) *
        (∫⁻ k : DiracMomentum in momentumExterior R,
          ENNReal.ofReal ‖radialContactOperator e h₁ h₂ k‖) =
      ENNReal.ofReal (e^2 / (2*Real.pi^2)) *
        ∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * contactNormProfile h₁ h₂ u) := by
  have hp := contactNormProfile_continuousOn hh₁ hh₂
  have hi := nonnegative_radial_norm_sq_four_exterior_of_continuousOn
    (fun u => ENNReal.ofReal (contactNormProfile h₁ h₂ u)) hR
    (ENNReal.continuous_ofReal.comp_continuousOn hp)
  have hrad : (∫⁻ u : ℝ in Ioi (R^2),
      ENNReal.ofReal u * ENNReal.ofReal (contactNormProfile h₁ h₂ u)) =
      ∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * contactNormProfile h₁ h₂ u) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (ENNReal.ofReal_mul (le_trans (sq_nonneg R) hu.le)).symm
  simp_rw [radialContactOperator_norm,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 8*e^2)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal ((2*Real.pi)^(-4 : ℤ)) *
      (ENNReal.ofReal (8*e^2) * (∫⁻ k : EuclideanSpace ℝ (Fin 4) in {k | R < ‖k‖},
        ENNReal.ofReal (contactNormProfile h₁ h₂ (‖k‖^2)))) = _
  rw [hi, hrad, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)^(-4 : ℤ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)^(-4 : ℤ) * (8*e^2))]
  congr 1
  congr 1
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The actual constant-background trace-log difference has exactly the
operator represented in the norm test, component by component. -/
theorem radialContactOperator_actual_logdet {F h₁ h₂ : ℝ → ℝ} {u₀ m : ℝ}
    (hm : 0 < m) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hh : ∀ u, u₀ < u → HasDerivAt (radialDamperPotential F) (h₁ u) u)
    (hh₁ : ∀ u, u₀ < u → HasDerivAt h₁ (h₂ u) u)
    (e : ℝ) (k : DiracMomentum) (hk : u₀ < ‖k‖^2) (i j : Fin 4) :
    (radialContactOperator e h₁ h₂ k (EuclideanSpace.single j 1)) i =
      radialLogdetContactDifference F m e k i j := by
  rw [radialLogdetContactDifference_eq hm hpos hh hh₁ e k hk]
  exact radialContactOperator_actual_hessian hh hh₁ e k hk i j

theorem radialContactOperator_continuousOn (e : ℝ) (h₁ h₂ : ℝ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hh₁ : ContinuousOn h₁ (Ioi (R^2)))
    (hh₂ : ContinuousOn h₂ (Ioi (R^2))) :
    ContinuousOn (radialContactOperator e h₁ h₂) (momentumExterior R) := by
  have hs : ContinuousOn (fun k : DiracMomentum => ‖k‖^2) (momentumExterior R) :=
    (continuous_norm.pow 2).continuousOn
  have hm : MapsTo (fun k : DiracMomentum => ‖k‖^2) (momentumExterior R) (Ioi (R^2)) := by
    intro k hk
    exact (sq_lt_sq₀ hR (norm_nonneg k)).2 hk
  have h1 := hh₁.comp hs hm
  have h2 := hh₂.comp hs hm
  have hr : Continuous (fun k : DiracMomentum => (innerSL ℝ k).smulRight k) := by
    change Continuous (fun k : DiracMomentum =>
      ContinuousLinearMap.smulRightL ℝ DiracMomentum DiracMomentum (innerSL ℝ k) k)
    fun_prop
  exact ((continuousOn_const.mul h1).smul continuousOn_const).add
    ((continuousOn_const.mul h2).smul hr.continuousOn)

theorem positive_constant_mul_lintegral_finite_iff {c : ℝ} (hc : 0 < c)
    (I : ℝ≥0∞) : ENNReal.ofReal c * I < ∞ ↔ I < ∞ := by
  simp [lt_top_iff_ne_top, ENNReal.mul_eq_top, ENNReal.ofReal_eq_zero, not_le.mpr hc]

/-- The norm identity is an exact finiteness criterion when the charge is
nonzero, with the same exterior-only regularity as the source. -/
theorem radialContactOperator_integrable_iff {e R : ℝ} (he : e ≠ 0)
    (hR : 0 ≤ R) (h₁ h₂ : ℝ → ℝ) (hh₁ : ContinuousOn h₁ (Ioi (R^2)))
    (hh₂ : ContinuousOn h₂ (Ioi (R^2))) :
    IntegrableOn (radialContactOperator e h₁ h₂) (momentumExterior R) ↔
      (∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * contactNormProfile h₁ h₂ u)) < ∞ := by
  have hm := (radialContactOperator_continuousOn e h₁ h₂ hR hh₁ hh₂).aestronglyMeasurable (μ := volume)
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hid := radialContactOperator_norm_test e h₁ h₂ hR hh₁ hh₂
  have hleft := positive_constant_mul_lintegral_finite_iff
    (by positivity : 0 < (2*Real.pi)^(-4 : ℤ))
    (∫⁻ k : DiracMomentum in momentumExterior R,
      ENNReal.ofReal ‖radialContactOperator e h₁ h₂ k‖)
  have hright := positive_constant_mul_lintegral_finite_iff
    (by positivity : 0 < e^2/(2*Real.pi^2))
    (∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * contactNormProfile h₁ h₂ u))
  rw [hid] at hleft
  change AEStronglyMeasurable _ _ ∧ HasFiniteIntegral _ _ ↔ _
  rw [and_iff_right hm, hasFiniteIntegral_iff_norm]
  exact hleft.symm.trans hright

/-- The finite-dimensional equivalence in the source is proved for the
actual Hessian components, not supplied as a norm-equivalence hypothesis. -/
theorem contact_hessian_components_integrable_iff {h h₁ h₂ : ℝ → ℝ} {u₀ R e : ℝ}
    (hh : ∀ u, u₀ < u → HasDerivAt h (h₁ u) u)
    (hh₁ : ∀ u, u₀ < u → HasDerivAt h₁ (h₂ u) u)
    (hcont : ContinuousOn h₂ (Ioi u₀)) (hR : 0 ≤ R) (hbase : u₀ < R^2)
    (he : e ≠ 0) :
    (∀ i j, IntegrableOn (fun k => generalContactDifference h e k i j) (momentumExterior R)) ↔
      (∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * contactNormProfile h₁ h₂ u)) < ∞ := by
  have h1c : ContinuousOn h₁ (Ioi u₀) :=
    fun u hu => (hh₁ u hu).continuousAt.continuousWithinAt
  have hsub : Ioi (R^2) ⊆ Ioi u₀ := Ioi_subset_Ioi hbase.le
  have hcomp : (∀ i j, IntegrableOn (fun k => generalContactDifference h e k i j)
      (momentumExterior R)) ↔ IntegrableOn (radialContactOperator e h₁ h₂) (momentumExterior R) := by
    rw [IntegrableOn, euclideanOperator_integrable_iff_components]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply integrable_congr
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet]
      with k hk
    have hsq : u₀ < ‖k‖^2 := hbase.trans ((sq_lt_sq₀ hR (norm_nonneg k)).2 hk)
    exact (radialContactOperator_actual_hessian hh hh₁ e k hsq i j).symm
  exact hcomp.trans (radialContactOperator_integrable_iff he hR h₁ h₂
    (h1c.mono hsub) (hcont.mono hsub))

/-- A multiplier with a nonzero limit and bounded scalar flux can nevertheless
have an infinite exterior integral of the actual contact-operator norm. This is the source's explicit
counterexample to reversing the trace test. -/
theorem nonzero_limit_contact_operator_norm_infinite {e R : ℝ}
    (he : e ≠ 0) (hR : 0 ≤ R) :
    ENNReal.ofReal ((2*Real.pi)^(-4 : ℤ)) *
      (∫⁻ k : DiracMomentum in momentumExterior R,
        ENNReal.ofReal ‖radialContactOperator e (fun u => 1/(1+u)^2)
          (fun u => -2/(1+u)^3) k‖) = ∞ := by
  have hden (u : ℝ) (hu : u ∈ Ioi (R^2)) : 1 + u ≠ 0 := by
    have := sq_nonneg R
    have hu' : R^2 < u := hu
    linarith
  have h1 : ContinuousOn (fun u : ℝ => 1/(1+u)^2) (Ioi (R^2)) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun u hu => pow_ne_zero 2 (hden u hu))
  have h2 : ContinuousOn (fun u : ℝ => -2/(1+u)^3) (Ioi (R^2)) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
      (fun u hu => pow_ne_zero 3 (hden u hu))
  rw [radialContactOperator_norm_test e _ _ hR h1 h2]
  change ENNReal.ofReal (e^2/(2*Real.pi^2)) *
      (∫⁻ u : ℝ in Ioi (R^2), ENNReal.ofReal (u * nonzeroLimitContactNormProfile u)) = ∞
  rw [nonzeroLimitContactNormProfile_lintegral_eq_top (sq_nonneg R)]
  exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))

end UV
