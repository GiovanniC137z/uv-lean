import UV.CTOpenPhase
import UV.CTOpenBounds
import UV.CTRootedTorus

/-! Charged endpoints and determinant components of one fixed-torus
coefficient. The two endpoints carry opposite evaluations of the
same measured temporal primitive. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

/-- A finite list of scalar source modes. Momentum assignments can
use the full set of independent photon variables. -/
structure CTEnds (Q P : Type*) [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  initial : ThinCurrentPlane
  final : ThinCurrentPlane
  count : ℕ
  momentum : Fin count → Q → Spatial
  frequency : Fin count → Q → ℝ
  spatial : ∀ i, Measurable (momentum i)
  temporal : ∀ i, Measurable (frequency i)
  amplitude : Fin count → P →L[ℝ] ℂ

namespace CTEnds
variable (e : CTEnds Q P) {v : ℝ} (c : GradedGaugeCutoff v) {a : ℝ}

def exponent (a : ℝ) (s : Q) : P →L[ℝ] ℂ :=
  ∑ i, (c.measuredFunctional a (e.frequency i s) (e.momentum i s) e.final (e.amplitude i) -
    c.measuredFunctional a (e.frequency i s) (e.momentum i s) e.initial (e.amplitude i))

def phase (a : ℝ) (s : Q) (y : P) := Complex.exp (e.exponent c a s y)

theorem phase_smooth (s : Q) : ContDiff ℝ ∞ (e.phase c a s) :=
  (e.exponent c a s).contDiff.cexp

theorem phase_eq (a : ℝ) (s : Q) (y : P) :
    e.phase c a s y = Complex.exp (Complex.I*((∑ i,
      (c.measuredMode a (e.frequency i s) (e.momentum i s) (e.amplitude i y) e.final -
       c.measuredMode a (e.frequency i s) (e.momentum i s) (e.amplitude i y) e.initial)):ℝ)) := by
  simp only [phase,exponent,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply,
    GradedGaugeCutoff.measuredFunctional_apply,Complex.ofReal_sum,Complex.ofReal_sub,Finset.mul_sum,mul_sub]

theorem phase_jets (hv : 0<v) (ha : 0<a) (us : List P) :
    CTBound (fun s => ctJet us (e.phase c a s) 0) := by
  apply ct_phase_jets
  intro y
  simp only [exponent,ContinuousLinearMap.sum_apply,sub_eq_add_neg]
  refine CTBound.sum Finset.univ (F:=fun i s =>
    c.measuredFunctional a (e.frequency i s) (e.momentum i s) e.final (e.amplitude i) y +
      -c.measuredFunctional a (e.frequency i s) (e.momentum i s) e.initial (e.amplitude i) y) ?_
  intro i
  exact (c.measured_bound hv ha (e.temporal i) (e.spatial i) _ _ _).add
    (c.measured_bound hv ha (e.temporal i) (e.spatial i) _ _ _).neg

end CTEnds

local notation "Slot" => EuclideanSpace ℂ ι

structure CTExternal (ι Q P K : Type*) [Fintype ι] [MeasurableSpace Q] [NormedAddCommGroup P]
    [NormedSpace ℝ P] where
  ends : CTEnds Q P
  root : Q → RootMomentum
  measurable : Measurable root
  labels : List P
  row : K
  column : K
  bra : Q → UnitVector (EuclideanSpace ℂ ι)
  ket : Q → UnitVector (EuclideanSpace ℂ ι)
  left : Measurable (fun q => (bra q).val)
  right : Measurable (fun q => (ket q).val)

namespace CTAction
variable {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)
    {v₀ : ℝ} (c : GradedGaugeCutoff v₀) {a : ℝ}

def fullShift := A.source M.mass (r:=fun _ => 1) measurable_const (by simp)

def openCoefficient (a : ℝ) (e : CTExternal ι Q P K) :=
  A.fullShift.openAmplitude (e.ends.phase c a) e.root e.labels e.row e.column e.bra e.ket

theorem open_prepared (a : ℝ) (e : CTExternal ι Q P K) :
    ∀ᶠ S : Finset K in atTop, ∃ hi : e.row ∈ S, ∃ hj : e.column ∈ S, ∀ s : Q,
      let D := A.fullShift.restrictD S s (e.root s)
      let R := ctJet e.labels (fun y => e.ends.phase c a s y • (D y)⁻¹) 0
      A.openCoefficient c a e s = ⟪(e.bra s).val, Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
        (ctBlock R ⟨e.row,hi⟩ ⟨e.column,hj⟩) (e.ket s).val⟫ := by
  filter_upwards [A.fullShift.open_stabilize M.mass_pos e.labels e.row e.column] with S h
  obtain ⟨hi,hj,h⟩ := h
  refine ⟨hi,hj,fun s => ?_⟩
  dsimp only
  rw [h s (e.root s) _ (e.ends.phase_smooth c s)]
  rfl

theorem open_uniform [Nonempty ι] (hv : 0<v₀) (ha : 0<a) (e : CTExternal ι Q P K) :
    CTBound (A.openCoefficient c a e) :=
  A.fullShift.open_amplitude M.mass_pos measurable_const (e.ends.phase_jets c hv ha)
    e.measurable e.labels e.row e.column e.bra e.ket e.left e.right

end CTAction

/-- Arbitrary multiplicities of closed components and elementary open
lines. This includes the empty product, bridges, pure photon coefficients,
and each signed term of the external fermion permutation sum. -/
theorem ct_prepared_graph [Nonempty ι] {J C O : Type*} [Fintype J] [Fintype C] [Fintype O]
    {n : ℕ} {v₀ a : ℝ} (M : GradedMatterModel ι) (c : GradedGaugeCutoff v₀) (hν : 0<v₀) (ha : 0<a)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTAction M.rooted (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (B : O → CTAction M.rooted (GradedChordSpace J) P K) (e : O → CTExternal ι (GradedChordSpace J) P K) :
    Integrable (ctTorusGraph M c a src dst u v b tree chord A us k (fun i => (B i).openCoefficient c a (e i)))
      ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
        (Measure.pi fun _ : C => gradedChargedMeasure)) :=
  ct_torus_graph_absolute M c hν ha src dst u v b tree chord A us k _
    (fun i => (B i).open_uniform c hν ha (e i))

end UV.SectorPlane
