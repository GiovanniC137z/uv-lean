import UV.CTDepthEnds
import UV.CTRootedTorus

/-! A simultaneous finite section for the complete mixed torus graph.
All charged components use the same restriction. The external phases
below have already passed their measured scalar factors to the lines. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ


namespace CTAction
variable {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)

def closedSection (us : List P) (k : K) (S : Finset K) (s : Q) (x : GradedChargedLoop) : ℂ :=
  if h : k ∈ S then ctJet us (A.basedLog M.mass S s (M.chargedPoint x) ⟨k,h⟩) 0 else 0

def openSection (e : CTExternal ι Q P K) (S : Finset K) (s : Q) : ℂ :=
  if hi : e.row ∈ S then if hj : e.column ∈ S then
    let D := A.fullShift.restrictD S s (e.root s)
    let R := ctJet e.labels (fun y => e.ends.reducedPhase s y • (D y)⁻¹) 0
    ⟪(e.bra s).val, Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
      (ctBlock R ⟨e.row,hi⟩ ⟨e.column,hj⟩) (e.ket s).val⟫
  else 0 else 0

theorem closed_sections (us : List P) (k : K) :
    ∀ᶠ S in atTop, A.closedSection us k S = A.torusCoefficient us k := by
  filter_upwards [A.torus_prepared us k] with S h
  funext s x
  rw [closedSection,dif_pos h.1]
  exact h.2 h.1 s x

theorem open_sections (e : CTExternal ι Q P K) :
    ∀ᶠ S in atTop, A.openSection e S = A.openRow e := by
  filter_upwards [A.fullShift.open_stabilize M.mass_pos e.labels e.row e.column] with S h
  obtain ⟨hi,hj,eq⟩ := h
  funext s
  rw [openSection,dif_pos hi,dif_pos hj]
  dsimp only
  rw [eq s (e.root s) _ (e.ends.reduced_smooth s)]
  rfl

end CTAction

variable {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTRootedSource (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) P K) (e : O → CTExternal ι (GradedChordSpace J) P K)

def ctSectionGraph (M : GradedMatterModel ι) (a : ℝ) (S : Finset K) :=
  UV.wilsonJointFactors (fun q => gradedPhotonWord c M.spacing a src dst u v b tree chord q *
    ∏ i, ((B i).action M.rooted).openSection (e i) S q)
    (fun i => ((A i).action M.rooted).closedSection (us i) (k i) S)

/-- Stabilization holds before the joint integration in all carrier
and photon variables. A single finite set of modes covers the entire
derivative, including zero-length open words and all mixed contacts. -/
theorem ct_gauged_graphs [Nonempty ι] (M : GradedMatterModel ι) (hv : 0<v₀) {a : ℝ} (ha : 0<a) :
    let F := ctTorusGraph M c a src dst u v b tree chord (fun i => (A i).action M.rooted) us k
      (fun i => ((B i).action M.rooted).openRow (e i))
    (∀ᶠ S in atTop, ctSectionGraph c src dst u v b tree chord A us k B e M a S = F) ∧
    Integrable F ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
      (Measure.pi fun _ : C => gradedChargedMeasure)) := by
  intro F
  refine ⟨?_,ct_torus_graph_absolute M c hv ha src dst u v b tree chord _ us k _
    (fun i => ((B i).action M.rooted).open_row_bound (e i))⟩
  have hc := eventually_all.mpr (fun i => ((A i).action M.rooted).closed_sections (us i) (k i))
  have ho := eventually_all.mpr (fun i => ((B i).action M.rooted).open_sections (e i))
  filter_upwards [hc,ho] with S cs os
  simp only [ctSectionGraph,F,ctTorusGraph,cs,os]

end UV.SectorPlane
