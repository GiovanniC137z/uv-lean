import UV.TraceIntervalHessian
/-! Complex Euclidean Fourier coefficients are treated as the two real
parts of the quadratic form with the same endpoint Hessian. -/
noncomputable section
namespace UV.TraceInterval
open Matrix Real
open scoped Matrix

def coeff (L k:ℝ) (v w:Endpoints) (y:ℝ) :=
  (mode L k v y : ℂ) + (mode L k w y : ℂ)*Complex.I
def prime (L k:ℝ) (v w:Endpoints) (y:ℝ) :=
  (slope L k v y : ℂ) + (slope L k w y : ℂ)*Complex.I

theorem complex_mode {L k:ℝ} (hL:0<L) (hk:0<k) (v w:Endpoints) :
    coeff L k v w 0=(v 0:ℂ)+(w 0:ℂ)*Complex.I ∧
    coeff L k v w L=(v 1:ℂ)+(w 1:ℂ)*Complex.I ∧
    ∀ y, HasDerivAt (coeff L k v w) (prime L k v w y) y ∧
      HasDerivAt (prime L k v w) ((k:ℂ)^2*coeff L k v w y) y := by
  refine ⟨by rw [coeff,(endpoints hL hk v).1,(endpoints hL hk w).1],
    by rw [coeff,(endpoints hL hk v).2,(endpoints hL hk w).2],fun y=>?_⟩
  obtain ⟨a,b⟩ := mode_equation L k v y
  obtain ⟨c,d⟩ := mode_equation L k w y
  refine ⟨a.ofReal_comp.add (c.ofReal_comp.mul_const Complex.I),?_⟩
  convert b.ofReal_comp.add (d.ofReal_comp.mul_const Complex.I) using 1
  unfold coeff
  push_cast
  ring

theorem complex_energy {L k:ℝ} (hL:0<L) (hk:0<k) (v w:Endpoints) :
    (∫ y in (0:ℝ)..L, ‖prime L k v w y‖^2 + k^2 * ‖coeff L k v w y‖^2)/(2*L) =
        (v ⬝ᵥ (hessian L k *ᵥ v)+w ⬝ᵥ (hessian L k *ᵥ w))/2 := by
  have h (y:ℝ) :
      ‖prime L k v w y‖^2 + k^2 * ‖coeff L k v w y‖^2 = density L k v y + density L k w y := by
    simp [prime,coeff,Complex.sq_norm,Complex.normSq_apply,density]
    ring
  have i (u:Endpoints) : IntervalIntegrable (density L k u) MeasureTheory.volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold density slope mode
    fun_prop
  simp_rw [h]
  rw [intervalIntegral.integral_add (i v) (i w),add_div]
  exact (congrArg₂ (·+·) (boundary_energy hL hk v)
    (boundary_energy hL hk w)).trans (add_div _ _ _).symm

end UV.TraceInterval
