import UV.CTObservedLine
import UV.CTObservedWords

/-! Read each internal field in the graph before any soft or primitive
factor has been extracted. Endpoint labels are purely combinatorial. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

inductive CTObservation (P E : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  | internal (j : E × Bool) (z : ℂ) (e : UnitVector ThinCurrentPlane) (L : CTReadout P)
  | transverse (z : ℂ) (k : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (L : CTReadout P)
  | other (u : P)

namespace CTObservation
variable (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (X : ThinCurrentPlane) {v : ℝ} (c : GradedGaugeCutoff v)

def read (q : B.Chord → OSFourSpace) : CTObservation P E → P
  | .internal j z e L => L.observeLine z e X c (line j.1) j.2 (B.flow b q j.1)
  | .transverse z k e L => L.value (ctSelectedMode z k k X e)
  | .other u => u

def mark (q : B.Chord → OSFourSpace) : CTObservation P E → CTRootedMark P E
  | .internal j z e L => .internal j (L.normalizeLine z e X (line j.1) j.2 (B.flow b q j.1))
  | .transverse z k e L => .transverse z k e L
  | .other u => .other u

theorem direct (q) (p : CTObservation P E) :
    (mark B b line X q p).physical X (ctInsertion B line c b q) = read B b line X c q p := by
  cases p with
  | internal j z e L => simp only [mark,CTRootedMark.physical,ctInsertion,read]; exact (L.line_sample z e X c (line j.1) j.2 (B.flow b q j.1)).symm
  | transverse z k e L => rfl
  | other u => rfl

theorem label (q) (p : CTObservation P E) :
    (mark B b line X q p).endLabel = (mark B b line X 0 p).endLabel := by cases p <;> simp only [mark,CTRootedMark.endLabel]

theorem factor (q) (p : CTObservation P E) :
    (mark B b line X q p).external = (mark B b line X 0 p).external := by cases p <;> simp only [mark,CTRootedMark.external]

def unit (p : CTObservation P E) (s : S × (B.Chord → OSFourSpace)) :=
  (mark B b line X s.2 p).normalized X

theorem unit_observed (p : CTObservation P E) :
    CTObserved (unit (S:=S) B b line X p) := by
  unfold unit
  cases p <;> simp only [mark,CTRootedMark.normalized]
  case internal j z e L =>
    exact L.line_observed z e X (line j.1) j.2
      ((B.measurable_flow b j.1).comp (measurable_snd (α:=S)))
  case transverse z k e L => exact .fixed (L.value (ctNormalizedMode z k k X e))
  case other u => exact .fixed u

def list (X : C → ThinCurrentPlane) (D : C → List (CTObservation P E)) (q : B.Chord → OSFourSpace) :=
  fun i => (D i).map (mark B b line (X i) q)

theorem all_ends (X : C → ThinCurrentPlane) (D : C → List (CTObservation P E))
    (h : ctAllEnds (list B b line X D 0)) (q) :
    ctAllEnds (list B b line X D q) := by
  unfold ctAllEnds list at *
  have e (i : C) : CTRootedMark.endLabel ∘ (mark (P:=P) B b line (X i) q) =
      CTRootedMark.endLabel ∘ (mark B b line (X i) 0) :=
    funext (label B b line (X i) q)
  simp only [List.filterMap_map] at *
  simp_rw [e]
  exact h

theorem same_external (X : C → ThinCurrentPlane) (D : C → List (CTObservation P E)) (q) :
    ctExternalFactor (list B b line X D q) = ctExternalFactor (list B b line X D 0) := by
  have e (i : C) : CTRootedMark.external ∘ (mark (P:=P) B b line (X i) q) =
      CTRootedMark.external ∘ (mark B b line (X i) 0) :=
    funext (factor B b line (X i) q)
  simp only [ctExternalFactor,list,List.map_map,e]

end CTObservation
end UV.SectorPlane
