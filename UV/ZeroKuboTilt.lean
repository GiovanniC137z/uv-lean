import UV.ZeroKuboMetric

/-! The logarithm is bounded at each finite volume. Only its
central second difference will have to be uniform in volume.
Every real linear tilt is integrable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
structure BoundedLog (V : Cube n → ℝ) : Prop where
  cont : Continuous V
  top : ∃ A : ℝ,∀ x,V x≤A

def Curvature (V : Cube n → ℝ) (δ : ℝ) :=
  ∀ x h, |V (x+h)+V (x-h)-2*V x| ≤ δ*quad h

def exponent (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  V x-quad x/2+t*probe u x
def tilt (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  Real.exp (exponent V u t x)
def Z (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := ∫ x,tilt V u t x

theorem exponent_pair (V : Cube n → ℝ) (u x h : Cube n) (t : ℝ) :
    exponent V u t (x+h)+exponent V u (-t) (x-h) =
      2*exponent V u 0 x+(V (x+h)+V (x-h)-2*V x)+(2*t*probe u h-quad h) := by
  unfold exponent
  linear_combination -1/2 * even_quad x h + t * pair_diff u x h

variable {V : Cube n → ℝ} (hv : BoundedLog V)
include hv
theorem tilt_light (u : Cube n) (t : ℝ) : Light (tilt V u t) := by
  obtain ⟨A,hA⟩ := hv.top
  refine ⟨((hv.cont.sub ((quad_cont n).div_const _)).add
    (continuous_const.mul (probe_cont u))).rexp,fun _ => Real.exp_pos _,
    Real.exp (A+t^2*quad u),(Real.exp_pos _).le,fun x => ?_⟩
  rw [tilt,exponent,wide_eq,←Real.exp_add,Real.exp_le_exp]
  have h := quad_nonneg (x-(2*t) • u)
  rw [quad_gap] at h
  linarith [hA x]

theorem Z_pos (u : Cube n) (t : ℝ) : 0<Z V u t := by
  have h := tilt_light hv u t
  exact integral_pos_of_integrable_nonneg_nonzero h.cont (light_int h)
    (fun x => (h.pos x).le) (h.pos 0).ne'

omit hv
theorem light_scale {f : Cube n → ℝ} (h : Light f) {c : ℝ} (hc : 0<c) :
    Light (fun x => c*f x) := by
  obtain ⟨A,ha,hA⟩ := h.dom
  exact ⟨continuous_const.mul h.cont,fun _ => mul_pos hc (h.pos _),
    c*A,mul_nonneg hc.le ha,fun x => by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hA x) hc.le⟩

end UV.SlabPhoton
