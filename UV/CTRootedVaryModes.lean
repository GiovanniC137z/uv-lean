import UV.CTRootedVaryLinear

/-! Real and imaginary slot coordinates span the values of a fixed
finite readout as its momentum varies. No dimension assumption on
the electric source space is needed. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

inductive CTMoving : (Q → P) → Prop where
  | fixed (v : P) : CTMoving (fun _ => v)
  | add {f g} : CTMoving f → CTMoving g → CTMoving (fun y => f y + g y)
  | scale {f} (a : Q → ℝ) (M : ℝ) (bound : ∀ y, |a y| ≤ M) :
      CTMoving f → CTMoving (fun y => a y • f y)

theorem CTMoving.sum {J : Type*} (S : Finset J) {f : J → Q → P} (h : ∀ j, CTMoving (f j)) :
    CTMoving (fun y => ∑ j ∈ S, f j y) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .fixed 0
  | insert j S hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem CTMoving.complex (L : ℂ →L[ℝ] P) (z : Q → ℂ) {M : ℝ} (h : ∀ y, ‖z y‖ ≤ M) :
    CTMoving (fun y => L (z y)) := by
  have re := (CTMoving.fixed (L 1)).scale (fun y => (z y).re) M
    (fun y => (Complex.abs_re_le_norm _).trans (h y))
  have im := (CTMoving.fixed (L Complex.I)).scale (fun y => (z y).im) M
    (fun y => (Complex.abs_im_le_norm _).trans (h y))
  convert re.add im using 1
  funext y
  rw [← map_smul,← map_smul,← map_add]
  simp only [Complex.real_smul,mul_one,Complex.re_add_im]

theorem CTReadout.moving (L : CTReadout P) (z : ℂ) (k p : Q → ThinCurrentPlane)
    (X : ThinCurrentPlane) (e : Q → UnitVector ThinCurrentPlane) :
    CTMoving (fun y => L.value (ctNormalizedMode z (k y) (p y) X (e y))) := by
  let f := fun i y => ctNormalizedMode z (k y) (p y) X (e y) (L.point i) (L.velocity i)
  exact CTMoving.sum Finset.univ (f := fun i y => L.coordinate i (f i y)) (fun i =>
    CTMoving.complex (L.coordinate i) (f i) (fun y => ct_normalized_bound _ _ _ _ _ _ _))

/-- A fixed incidence may carry a different incoming momentum and
unit polarization for every choice of external data. -/
inductive CTVaryingMark (Q P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  | fixed (u : P)
  | transverse (z : ℂ) (k : Q → ThinCurrentPlane)
      (e : Q → UnitVector ThinCurrentPlane) (L : CTReadout P)

namespace CTVaryingMark

def normalized (X : ThinCurrentPlane) : CTVaryingMark Q P → Q → P
  | .fixed u => fun _ => u
  | .transverse z k e L => fun y => L.value (ctNormalizedMode z (k y) (k y) X (e y))

def physical (X : ThinCurrentPlane) : CTVaryingMark Q P → Q → P
  | .fixed u => fun _ => u
  | .transverse z k e L => fun y => L.value (ctSelectedMode z (k y) (k y) X (e y))

def momentum : CTVaryingMark Q P → Q → Option OSFourSpace
  | .fixed _ => fun _ => none
  | .transverse _ k _ _ => fun y => some (k y)

theorem moving (X : ThinCurrentPlane) (a : CTVaryingMark Q P) : CTMoving (a.normalized X) := by
  cases a with
  | fixed u => exact .fixed _
  | transverse z k e L => exact L.moving z k k X e

theorem physical_eq (X : ThinCurrentPlane) (a : CTVaryingMark Q P) (y : Q) :
    a.physical X y = ctSoft (a.momentum y) • a.normalized X y := by
  cases a with
  | fixed u => simp [physical,normalized,momentum,ctSoft]
  | transverse z k e L =>
    simp only [physical,ct_selected_mode_factor z (k y) (k y) X (e y) (fun _ _ => rfl),L.scale]
    rfl

end CTVaryingMark
end UV.SectorPlane
