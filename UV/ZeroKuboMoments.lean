import UV.ZeroKuboSandwich
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate a real exponential tilt under the integral. The
dominant consists of two fixed tilts of the same density, one in
each direction, and controls every prescribed polynomial order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
def inserted (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) (x : Cube n) :=
  (probe u x)^j*tilt V u t x

theorem cost_exp (y : ℝ) (j : ℕ) : |y|^j≤Real.exp (j*|y|) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |y|]) _

theorem tilt_dom (V : Cube n → ℝ) (j : ℕ) {t s : ℝ} (hs : |t|+j≤s) (x : Cube n) :
    ‖inserted V u j t x‖≤tilt V u s x+tilt V u (-s) x := by
  have hp := Real.exp_pos (exponent V u t x)
  rw [inserted,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (show 0<tilt V u t x from hp)]
  apply (mul_le_mul_of_nonneg_right (cost_exp _ _) hp.le).trans
  rw [←Real.exp_add]
  have ht := mul_le_mul_of_nonneg_right hs (abs_nonneg (probe u x))
  have hq := le_abs_self (t*probe u x)
  rw [abs_mul] at hq
  rcases le_total 0 (probe u x) with h|h
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg h] at ht hq ⊢
    unfold exponent
    linarith
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos h] at ht hq ⊢
    unfold exponent
    linarith

theorem insert_step (V : Cube n → ℝ) (j : ℕ) (x : Cube n) (t : ℝ) :
    HasDerivAt (fun s => inserted V u j s x) (inserted V u (j+1) t x) t := by
  have he : HasDerivAt (fun s => exponent V u s x) (probe u x) t := by
    simpa only [one_mul,exponent] using
      ((hasDerivAt_id' t).mul_const (probe u x)).const_add (V x-quad x/2)
  convert he.exp.const_mul ((probe u x)^j) using 1
  unfold inserted tilt
  ring

include hv
theorem inserted_cont (j : ℕ) (t : ℝ) : Continuous (inserted V u j t) :=
  ((probe_cont u).pow j).mul (tilt_light hv u t).cont

theorem inserted_int (j : ℕ) (t : ℝ) : Integrable (inserted V u j t) :=
  ((light_int (tilt_light hv u (|t|+j))).add (light_int (tilt_light hv u (-(|t|+j))))).mono'
    (inserted_cont hv u j t).aestronglyMeasurable (ae_of_all _ (tilt_dom u V j le_rfl))

def moment (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) := ∫ x,inserted V u j t x

theorem moment_step (j : ℕ) (t : ℝ) :
    HasDerivAt (moment V u j) (moment V u (j+1) t) t := by
  let s := |t|+1+((j+1:ℕ):ℝ)
  have hh (r) (hr : r∈Metric.ball t 1) : |r|+((j+1:ℕ):ℝ)≤s := by
    have h := Metric.mem_ball.mp hr
    rw [Real.dist_eq] at h
    unfold s
    linarith [abs_sub_abs_le_abs_sub r t]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=inserted V u j) (F':=inserted V u (j+1)) (μ:=volume) (x₀:=t)
    (bound:=fun x => tilt V u s x+tilt V u (-s) x) zero_lt_one
    (.of_forall fun r => (inserted_cont hv u j r).aestronglyMeasurable)
    (inserted_int hv u j t) (inserted_cont hv u (j+1) t).aestronglyMeasurable
    (ae_of_all _ fun x r hr => tilt_dom u V _ (hh r hr) x)
    ((light_int (tilt_light hv u s)).add (light_int (tilt_light hv u (-s))))
    (ae_of_all _ fun x r _ => insert_step u V j x r)).2

theorem Z_step (t : ℝ) : HasDerivAt (Z V u) (moment V u 1 t) t := by
  have h : moment V u 0=Z V u := by ext; simp [moment,inserted,Z]
  rw [←h]
  exact moment_step hv u 0 t

end UV.SlabPhoton
