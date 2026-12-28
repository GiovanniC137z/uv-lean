import UV.ZeroStableProbe
import UV.ZeroRayLattice

/-! On a translated charged grid each coordinate sweep is periodic. A bound on its N-th derivative yields an error of order d^N. The proof applies directly to complex traces and spin matrices. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.PhysicalShift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Ladder : ℕ → (ℝ → E) → ℝ → Prop
  | 0, f, A => ∀ x, ‖f x‖ ≤ A
  | n+1, f, A => ∃ g : ℝ → E, (∀ x, HasDerivAt f (g x) x) ∧ Ladder n g A

theorem periodic_step {d : ℝ} {f g : ℝ → E} (hp : Function.Periodic f d)
    (h : ∀ x, HasDerivAt f (g x) x) : Function.Periodic g d := by
  intro x
  have hc : HasDerivAt (fun y => f (y+d)) (g (x+d)) x := by
    simpa only [Function.comp_def,one_smul] using
      (h (x+d)).scomp x ((hasDerivAt_id' x).add_const d)
  exact (hc.congr_of_eventuallyEq (.of_forall fun y => (hp y).symm)).unique (h x)

theorem periodic_derivative {d A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) {f g : ℝ → E}
    (hp : Function.Periodic f d) (hf : ∀ x, HasDerivAt f (g x) x)
    {n : ℕ} (hg : Ladder n g A) (x : ℝ) : ‖g x‖ ≤ A*d^n := by
  induction n generalizing f g x with
  | zero => simpa using (show ∀ x, ‖g x‖ ≤ A from hg) x
  | succ n ih =>
    obtain ⟨w,hw,h⟩ := hg
    have hb : ∀ y, ‖w y‖ ≤ A*d^n := by
      intro y
      exact ih (periodic_step hp hf) hw h y
    have he : deriv f = g := funext fun t => (hf t).deriv
    have hv : deriv g = w := funext fun t => (hw t).deriv
    have hh := secant_error f (fun t => (hf t).differentiableAt)
      (he.symm ▸ (show Differentiable ℝ g from fun t => (hw t).differentiableAt))
      (by positivity : 0 ≤ A*d^n) (by rw [he,hv]; exact hb) x hd
    simpa only [he,secant,hp x,sub_self,smul_zero,zero_sub,norm_neg,pow_succ,mul_assoc] using hh

theorem oscillation {d A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) {f : ℝ → E}
    (hp : Function.Periodic f d) {n : ℕ} (h : Ladder (n+1) f A)
    (x y : ℝ) (hx : ‖y-x‖ ≤ d) : ‖f y - f x‖ ≤ A*d^(n+1) := by
  obtain ⟨g,hg,h⟩ := h
  have hb (t : ℝ) : ‖deriv f t‖ ≤ A*d^n := by
    rw [(hg t).deriv]
    exact periodic_derivative hd ha hp hg h t
  apply ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt)
    (fun t _ => hb t)
    (mem_univ x) (mem_univ y)).trans
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A*d^n)).trans_eq
    (by rw [pow_succ,mul_assoc])

end UV.ChargedGrid