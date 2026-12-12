import UV.CTFinishLimit

/-! Directional differentiation of sums and elementary amplitudes. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jetLineDerivative {f : P → E} (hf : ContDiff ℝ ∞ f) (vs : List P) (v x : P) :
    HasDerivAt (fun t : ℝ => ctJet vs f (x+t • v)) (ctJet (v::vs) f x) 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => ctJet vs f (x+t • v)) 0 :=
    (ctJet_smooth hf vs).differentiable (by simp) |>.differentiableAt.comp 0 (by fun_prop)
  exact h.hasDerivAt

theorem ctJet_add {f g : P → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (vs : List P) (x : P) :
    ctJet vs (fun y => f y + g y) x = ctJet vs f x + ctJet vs g x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [ctJet]
    simp only [ih]
    exact ((jetLineDerivative hf vs v x).add (jetLineDerivative hg vs v x)).deriv

theorem ctJet_const (c : E) (v : P) (vs : List P) (x : P) :
    ctJet (v::vs) (fun _ => c) x = 0 := by
  induction vs generalizing v x with
  | nil => simp [ctJet]
  | cons u us ih =>
    rw [ctJet]
    simp only [ih,deriv_const']

end Jets

theorem ctJet_amp {f : P → ℂ} (hf : ContDiff ℝ ∞ f) (M : Mat) (vs : List P) (x : P) :
    ctJet vs (fun y => f y • M) x = ctJet vs f x • M := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [ctJet]
    simp only [ih]
    exact ((jetLineDerivative hf vs v x).smul_const M).deriv

theorem ctJet_factor (c : ℂ) (f : P → Mat) (vs : List P) (x : P) :
    ctJet vs (fun y => c • f y) x = c • ctJet vs f x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [ctJet]
    simp only [ih]
    simp only [← Pi.smul_def,deriv_const_smul']
    rfl

end UV.SectorPlane
