import UV.CTTorusSewGauge

/-! The open section is evaluated at the original measured endpoint
phase. The same diagonal readout acts on every entry of the carrier
pencil, before the determinant or inverse is differentiated. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace
namespace UV.SectorPlane.CTSew

variable {E X Q K ι : Type*} [Fintype E] [Fintype X]
  [MeasurableSpace Q] [Fintype ι] [DecidableEq ι] [DecidableEq K]
  {M : GradedMatterModel ι} (A : CTAction M.rooted Q (Input E X) K)
  (e : CTExternal ι Q (Input E X) K) (S : Finset K) (l : List (Port E X × ℂ))

def physicalClosed (f : E × Bool → ℝ) (k : K) (s : Q) (x : GradedChargedLoop) :=
  if h : k∈S then
    ctJet ((l.map portMark).map Prod.snd)
      (fun y => A.basedLog M.mass S s (M.chargedPoint x) ⟨k,h⟩ (transfer f y)) 0
  else 0

theorem closed_eq (f : E × Bool → ℝ) (k : K) (s : Q) (x : GradedChargedLoop) :
    physicalClosed A S l f k s x =
      A.closedSection ((l.map portMark).map (direction f)) k S s x := by
  simp only [physicalClosed,CTAction.closedSection,jet_transfer,map_zero]

variable {v₀ : ℝ} (c : GradedGaugeCutoff v₀) (a : ℝ)

def physicalOpen (f : E × Bool → ℝ) (s : Q) :=
  if hi : e.row ∈ S then if hj : e.column ∈ S then
    let D := A.fullShift.restrictD S s (e.root s)
    let R := ctJet ((l.map portMark).map Prod.snd)
      (fun y => e.ends.phase c a s y • (D (transfer f y))⁻¹) 0
    ⟪(e.bra s).val, Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
      (ctBlock R ⟨e.row,hi⟩ ⟨e.column,hj⟩) (e.ket s).val⟫
  else 0 else 0

theorem open_eq (lines : E → GradedPhotonLine) (t : E → Q → OrderedTorusTransfer)
    (h : wired M.spacing lines t e.ends) (s : Q) :
    let f := input c M.spacing a lines t s
    physicalOpen A e S l c a f s =
      A.openSection (tagged e ((l.map portMark).map (direction f))) S s := by
  intro f
  let D := A.fullShift.restrictD S s (e.root s)
  let g := fun y => e.ends.reducedPhase s y • (D y)⁻¹
  have eq : (fun y => e.ends.phase c a s y • (D (transfer f y))⁻¹) = fun y => g (transfer f y) := by
    funext y
    rw [measured_phase c M.spacing a lines t e.ends h]
  have jets := jet_transfer g l f 0
  rw [map_zero,←eq] at jets
  dsimp only [g,D] at jets
  simp only [physicalOpen,CTAction.openSection,tagged,jets]

end UV.SectorPlane.CTSew
