import UV.WindingDiracTrace
import UV.ContinueWilsonFourierHeat

/-! The zero-order word is a trace per four-volume. Its four-spin
normalization is the one used for the magnetic subtraction. -/
noncomputable section
open MeasureTheory Real UV.MarkedRoot.OrderedAction UV.ExtendNativeHolonomy
namespace UV.ChargedWord

def vacuumTrace (t : ℝ) (k : OSFourSpace) : ℂ :=
  heat (n := 0) (r := 0) Fin.elim0 Fin.elim0 Fin.elim0 (fraction Fin.elim0) t k

theorem vacuumTrace_value (t : ℝ) (k : OSFourSpace) :
    vacuumTrace t k = (wilsonHeatWindow t k : ℂ) * 4 := by
  have h := fractions_sum (n := 0) (Fin.elim0 : Fin 0 → ℝ)
  rw [Fin.sum_univ_one] at h
  unfold vacuumTrace heat
  rw [Fin.sum_univ_one, h, route_start, add_zero, one_mul]
  simp [spin, wilsonHeatWindow, Matrix.trace_one]

theorem vacuum_density {t : ℝ} (ht : 0 < t) :
    (∫ k, vacuumTrace t k / (((2*π)^4 : ℝ) : ℂ)) = ((4/(4*π*t)^2 : ℝ) : ℂ) := by
  simp_rw [vacuumTrace_value]
  rw [integral_div, integral_mul_const, integral_complex_ofReal, wilson_heat_window_integral ht]
  push_cast
  field_simp
  ring

variable {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)

/-- The literal free term with its holonomy derivatives, omitting w=0. -/
theorem vacuum_integrable (θ : ℝ) (d : ℕ) :
    Integrable (fun y : Variables 0 Unit =>
      if y.1 = 0 then 0 else iteratedDeriv d
        (fun z => duration C 0 y.1 y.2.1 z * vacuumTrace y.2.1 y.2.2.2.2) θ)
      (law 0 (Measure.dirac ())) := by
  apply (free_coefficient C (normalization C 0) θ d).congr
  have ht : ∀ᵐ y ∂law 0 (Measure.dirac ()), 0 < y.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [ht] with ⟨w,t,s,x,k⟩ ht
  change 0 < t at ht
  have hs : s = Fin.elim0 := Subsingleton.elim _ _
  by_cases hw : w = 0
  · simp [marked, hw]
  simp only [marked, integrand, hw, if_false, mul_one, hs,
    duration_derivative C 0 d w t _ θ ht, vacuumTrace]

end UV.ChargedWord
