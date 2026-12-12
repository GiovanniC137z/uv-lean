import UV.CTTorusSewGraph

/-! Independent incident field coordinates, including arbitrarily many
external tests. The signed frequency at the second end is negative.
Endpoint phases are exponentials of the measured gauge primitive. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.CTSew

variable {E X Q : Type*}
abbrev Port (E X : Type*) := (E × Bool) ⊕ X
abbrev Input (E X : Type*) := Port E X → ℂ

def read (f : E × Bool → ℝ) (i : Port E X) := Sum.elim f (fun _ => 1) i

def transfer (f : E × Bool → ℝ) : Input E X →ₗ[ℝ] Input E X where
  toFun y i := read f i • y i
  map_add' y z := by funext i; simp [smul_add]
  map_smul' a y := by funext i; simp; ring

open Classical in
def portMark (v : Port E X × ℂ) : Mark (Input E X) E :=
  (Sum.elim some (fun _ => none) v.1,Pi.single v.1 v.2)

variable [Fintype E] [Fintype X]
theorem port_scale (f : E × Bool → ℝ) (v : Port E X × ℂ) :
    transfer f (portMark v).2 = direction f (portMark v) := by
  classical
  funext i
  have h : read f v.1=factor f (portMark v) := by
    rcases v with ⟨_|_,z⟩ <;> rfl
  by_cases hi : i=v.1
  · subst i; change read f v.1 • (portMark v).2 v.1 = _
    rw [h]; rfl
  · simp [transfer,portMark,direction,Pi.single_eq_of_ne hi]


theorem jet_transfer {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : Input E X → D) (l : List (Port E X × ℂ)) (f : E × Bool → ℝ) (x : Input E X) :
    ctJet ((l.map portMark).map Prod.snd) (fun y => g (transfer f y)) x =
      ctJet ((l.map portMark).map (direction f)) g (transfer f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => simp only [List.map_cons,ctJet,ih,map_add,map_smul,port_scale]

def isPhase (l : GradedPhotonLine) (side : Bool) : Prop :=
  match l with
  | .transverse .. => False
  | .coulomb i j => (if side then i else j)=GradedScalarEnd.endpoint

def signed {D : Type*} [Neg D] (s : Bool) (x : D) := if s then x else -x

variable [MeasurableSpace Q] {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (lines : E → GradedPhotonLine) (t : E → Q → OrderedTorusTransfer)

def wired (e : CTEnds Q (Input E X)) : Prop :=
  ∀ i, ∃ (p : E × Bool) (z : ℂ →L[ℝ] ℂ),
    isPhase (lines p.1) p.2 ∧
    (∀ q,e.frequency i q=signed p.2 (t p.1 q).2) ∧
    (∀ q,e.momentum i q=signed p.2 (orderedTorusMomentum δ (t p.1 q).1)) ∧
    ∀ y,e.amplitude i y=z (y (.inl p))

theorem phase_factor (x : OrderedTorusTransfer) (l : GradedPhotonLine) (s : Bool) (h : isPhase l s) :
    incidence c δ a x l s =
      Real.exp (-(a*‖signed s (orderedTorusMomentum δ x.1)‖))*
      (c.theta (signed s x.2)/signed s x.2) := by
  cases l with
  | transverse => exact h.elim
  | coulomb i j =>
    cases s <;> simp only [isPhase,Bool.false_eq_true,if_false,if_true] at h <;>
      simp [incidence,h,GradedScalarEnd.factor,signed]

def input (q : Q) (p : E × Bool) := incidence c δ a (t p.1 q) (lines p.1) p.2

theorem measured_phase (e : CTEnds Q (Input E X)) (h : wired δ lines t e) (q : Q) (y : Input E X) :
    e.phase c a q y = e.reducedPhase q (transfer (input c δ a lines t q) y) := by
  let F := input c δ a lines t q
  have eq (i) (Y) : c.measuredFunctional a (e.frequency i q) (e.momentum i q) Y (e.amplitude i) y =
      CTEnds.reducedMode (e.frequency i q) (e.momentum i q) Y (e.amplitude i) (transfer F y) := by
    obtain ⟨p,z,side,ν,r,amp⟩ := h i
    have hf : F p=Real.exp (-(a*‖e.momentum i q‖))*(c.theta (e.frequency i q)/e.frequency i q) := by
      rw [r q,ν q]; exact phase_factor c δ a _ _ _ side
    have hl : e.amplitude i (transfer F y)=e.amplitude i (F p • y) := by
      rw [amp,amp]; rfl
    have g : CTEnds.reducedMode (e.frequency i q) (e.momentum i q) Y (e.amplitude i) (transfer F y)=
        CTEnds.reducedMode (e.frequency i q) (e.momentum i q) Y (e.amplitude i) (F p • y) := by
      simp only [CTEnds.reducedMode,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,hl]
    rw [CTEnds.split_mode,←hf,g,map_smul,Complex.real_smul]
  simp only [CTEnds.phase,CTEnds.exponent,CTEnds.reducedPhase,CTEnds.reduced,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply,eq]
  rfl

end UV.SectorPlane.CTSew
