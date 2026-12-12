import UV.SpinGapPauli
import UV.ContinueCollarDirac

/-! Exact identification of the two real form costs with the complex
Pauli cost for each chirality, including the source and scalar shift.
The two chiral outputs occupy orthogonal components of the spinor. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.FurtherBoundaryCollar (spinMultiplier)
open UV.ContinueCollarDirac (diracUpper diracLower)

def complexTest (u v : radialTests) (r : ℝ) : ℂ := (u.val r : ℂ) + Complex.I * (v.val r : ℂ)

def pauliComponent (s : Fin 2) (ν β : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  if s = 0 then diracLower (spinMultiplier ν β) ψ else diracUpper (spinMultiplier ν β) ψ

theorem pauliComponent_sq (s : Fin 2) (ν β : ℝ) (u v : radialTests) (r : ℝ) :
    ‖pauliComponent s ν β (complexTest u v) r‖^2 =
      (deriv u.val r - chirality s * spinMultiplier ν β r * u.val r)^2 +
      (deriv v.val r - chirality s * spinMultiplier ν β r * v.val r)^2 := by
  have du := (u.property.1.differentiable (by simp) r).hasDerivAt
  have dv := (v.property.1.differentiable (by simp) r).hasDerivAt
  have d : HasDerivAt (complexTest u v) (((deriv u.val r : ℝ) : ℂ) +
      Complex.I * ((deriv v.val r : ℝ) : ℂ)) r :=
    du.ofReal_comp.add (dv.ofReal_comp.const_mul Complex.I)
  unfold pauliComponent chirality
  split <;> simp only [diracLower,diracUpper,d.deriv] <;> simp [Complex.sq_norm,Complex.normSq_apply,
    complexTest] <;> ring

theorem complex_pauli_action (ν β m : ℝ) (s : Fin 2) (t : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (u v : radialTests) :
    (∫ r, ‖complexTest u v r - ((f r : ℂ) + Complex.I * (g r : ℂ))‖^2 +
      t * (‖pauliComponent s ν β (complexTest u v) r‖^2 + m * ‖complexTest u v r‖^2)
      ∂radialMeasure) =
    pauliAction ν β m s t f u + pauliAction ν β m s t g v := by
  have hi (h : ℝ → ℝ) (hh : Continuous h) (p : radialTests) :
      Integrable (fun r => (p.val r-h r)^2 +
        t*((deriv p.val r-chirality s*spinMultiplier ν β r*p.val r)^2+m*p.val r^2))
        radialMeasure := by
    have hC := ((cutoff_mul_smooth p.property.1 p.property.2 (spinMultiplier_smooth ν β)).continuous)
    have hC' : Continuous (fun r => chirality s * spinMultiplier ν β r * p.val r) := by
      convert (continuous_const (y:=chirality s)).mul hC using 1
      funext r; ring
    have hD := p.property.1.continuous_deriv (by simp)
    exact ((((p.property.1.continuous.sub hh).pow 2).add
      (continuous_const.mul (((hD.sub hC').pow 2).add
        (continuous_const.mul (p.property.1.continuous.pow 2))))).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
  unfold pauliAction
  rw [←integral_add (hi f hf u) (hi g hg v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [pauliComponent_sq]
  simp [Complex.sq_norm,Complex.normSq_apply,complexTest]
  ring

end UV.SpinGap
