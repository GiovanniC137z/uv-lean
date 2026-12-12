import UV.CTRootedSewing
import UV.CTOpenMeasurable

/-! Finite readouts of actual transfer-dependent Fourier fields.
The directions of mixed derivatives can vary with the internal momenta.
Only the scalar coefficients in their finite real span need estimates. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

inductive CTObserved : (Q → P) → Prop where
  | fixed (x : P) : CTObserved (fun _ => x)
  | mix {x y : Q → P} {a b : Q → ℝ} (ha : CTBound a) (hb : CTBound b)
      (hx : CTObserved x) (hy : CTObserved y) :
      CTObserved (fun s => a s • x s + b s • y s)

namespace CTObserved
theorem add {x y : Q → P} (hx : CTObserved x) (hy : CTObserved y) :
    CTObserved (fun s => x s + y s) := by
  simpa only [one_smul] using mix (CTBound.const (1:ℝ)) (CTBound.const (1:ℝ)) hx hy

theorem sum {J : Type*} (S : Finset J) {f : J → Q → P} (h : ∀ j, CTObserved (f j)) :
    CTObserved (fun s => ∑ j ∈ S, f j s) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [sum_empty] using (fixed (Q:=Q) (0:P))
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

theorem coordinate (L : ℂ →L[ℝ] P) {f : Q → ℂ} (hf : CTBound f) :
    CTObserved (fun s => L (f s)) := by
  obtain ⟨hm,C,h⟩ := hf
  have a : CTBound (fun s => (f s).re) :=
    ⟨Complex.continuous_re.measurable.comp hm,C,fun s => (Complex.abs_re_le_norm _).trans (h s)⟩
  have b : CTBound (fun s => (f s).im) :=
    ⟨Complex.continuous_im.measurable.comp hm,C,fun s => (Complex.abs_im_le_norm _).trans (h s)⟩
  have e (s) : L (f s) = (f s).re • L 1 + (f s).im • L Complex.I := by
    rw [← map_smul,← map_smul,← map_add,Complex.real_smul,Complex.real_smul,
      mul_one,Complex.re_add_im]
  simp only [e]
  exact mix a b (fixed _) (fixed _)

theorem field (L : CTReadout P) {f : Q → CTFieldMode} (h : ∀ Y v, CTBound (fun s => f s Y v)) :
    CTObserved (fun s => L.value (f s)) :=
  sum Finset.univ (f:=fun j s => L.coordinate j (f s (L.point j) (L.velocity j)))
    (fun j => coordinate _ (h (L.point j) (L.velocity j)))

end CTObserved

theorem CTCombination.reals {J : Type*} {F : J → CTField Q ℂ} {f}
    (hf : CTCombination F f) {a : Q → ℝ} (ha : CTBound a) :
    CTCombination F (fun s x => a s • f s x) := by
  obtain ⟨m,C,h⟩ := ha
  simpa only [Complex.real_smul,smul_eq_mul] using hf.scale (fun s => (a s:ℂ))
    (Complex.continuous_ofReal.measurable.comp m) C (fun s => by simpa using h s)

end UV.SectorPlane
