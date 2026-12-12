import UV.NextInclusiveAngle

/-! Project e and its orthogonal unit tangent n into their rotation plane.
After absorbing the projected radius into the radial probability law,
the positive-part angular density is cos(θ−z)/2 on its moving semicircle. -/
noncomputable section
namespace UV.ShellTailTest
open Real MeasureTheory Filter Set
open scoped Topology

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

def arc (f : ℝ → ℝ) (z : ℝ) :=
  primitive f (z+π/2) - primitive f (z-π/2)

theorem arc_deriv {f : ℝ → ℝ} (hf : Continuous f) (z : ℝ) :
    HasDerivAt (arc f) (f (z+π/2) - f (z-π/2)) z := by
  have h (x : ℝ) : HasDerivAt (primitive f) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  simpa [arc,Function.comp_def] using
    ((h _).comp z ((hasDerivAt_id' z).add_const (π/2))).sub
      ((h _).comp z ((hasDerivAt_id' z).sub_const (π/2)))

def response (F : ℝ → ℝ) (z : ℝ) :=
  (∫ θ in z-π/2..z+π/2, cos (θ-z)*F θ)/2

def A (F : ℝ → ℝ) := arc (fun θ => cos θ * F θ)
def B (F : ℝ → ℝ) := arc (fun θ => sin θ * F θ)

theorem expansion {F : ℝ → ℝ} (hF : Continuous F) (z : ℝ) :
    response F z = (cos z * A F z + sin z * B F z)/2 := by
  have h (g : ℝ → ℝ) (hg : Continuous g) : arc g z =
      ∫ θ in z-π/2..z+π/2,g θ := by
    unfold arc primitive
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 (z-π/2))
      (hg.intervalIntegrable (z-π/2) (z+π/2))]
  unfold response A B
  rw [h _ (continuous_cos.mul hF),h _ (continuous_sin.mul hF),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [cos_sub]
  ring

theorem contact {F : ℝ → ℝ} (hF : Continuous F) :
    deriv (deriv (response F)) 0 = (F (π/2) + F (-(π/2)))/2 - response F 0 := by
  have hA := fun z => arc_deriv (continuous_cos.mul hF) z
  have hB := fun z => arc_deriv (continuous_sin.mul hF) z
  have hd : deriv (response F) = fun z => (-sin z*A F z + cos z*B F z)/2 := by
    funext z
    have d := (((hasDerivAt_cos z).mul (hA z)).add
      ((hasDerivAt_sin z).mul (hB z))).div_const 2
    rw [funext (expansion hF)]
    unfold A B
    simp only [Pi.add_apply,Pi.mul_apply] at d
    rw [d.deriv,cos_add,cos_sub,sin_add,sin_sub,cos_pi_div_two,sin_pi_div_two]
    ring
  have d := ((((hasDerivAt_sin 0).neg).mul (hA 0)).add
    ((hasDerivAt_cos 0).mul (hB 0))).div_const 2
  rw [hd,expansion hF]
  unfold A B
  simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply] at d
  rw [d.deriv]
  simp [sub_eq_add_neg]
  ring

end UV.ShellTailTest
