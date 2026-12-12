import UV.CTRootedMarks

/-! The bare connected coefficient at one electric order. Start with
undressed photon denominators and incidence-marked derivatives of the
localized determinant. The two ends of each edge are then collected
by exact reindexing, leaving the external transverse factors outside
an absolutely integrable joint kernel. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

def ctExternalFactor (marks : C → List (CTRootedMark P E)) : ℂ :=
  ((∏ i, ((marks i).map CTRootedMark.external).prod : ℝ) : ℂ)

def ctBareSewing (H : RootedHopping ι) (m : ℝ) {v : ℝ} (c : GradedGaugeCutoff v) (a : ℝ)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (r : C → S × (B.Chord → OSFourSpace) → ℝ)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (marks : C → List (CTRootedMark P E)) :=
  UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => ctBareLines B line a b s.2)
    (fun i s x => (U i).bareCoefficient H m
      ((marks i).map (CTRootedMark.physical (X i) (ctInsertion B line c b s.2))) (k i) (X i) s x (r i s))

theorem ct_bare_sewing_identity (H : RootedHopping ι) {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (marks : C → List (CTRootedMark P E))
    (he : ctAllEnds marks) (z) :
    ctBareSewing H m c a B b line r U k X marks z =
      ctExternalFactor marks * ctPointGraph H m c a B b line r U k X
        (fun i => (marks i).map (CTRootedMark.normalized (X i))) z := by
  simp only [ctBareSewing,ctPointGraph,UV.wilsonJointFactors,ctExternalFactor,
    fun i s x => (U i).bare_marks H hm (k i) (X i) s x (hI i s) (ctInsertion B line c b s.2) (marks i),
    Complex.real_smul,prod_mul_distrib,← Complex.ofReal_prod,ct_mark_product marks he,
    Complex.ofReal_mul,ct_photon_sewing]
  ring

/-- Simultaneous suppression and absolute integrability hold on the
same representation. The variables of the finite measure include
all interpolation and ray parameters, for example a product of
uniform measures on the unit interval. -/
theorem ct_bare_sewing_absolute [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (marks : C → List (CTRootedMark P E))
    (he : ctAllEnds marks) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    let G := ctBareSewing H m c a B b line r U k X marks
    let F := ctPointGraph H m c a B b line r U k X
      (fun i => (marks i).map (CTRootedMark.normalized (X i)))
    Integrable G ν ∧ Integrable F ν ∧ ∀ z, G z = ctExternalFactor marks * F z := by
  intro ν G F
  have h : Integrable F ν := ct_point_graph_absolute H hm c hv ha B b line μ hr hI U k X _
  have eq : G = fun z => ctExternalFactor marks * F z :=
    funext (ct_bare_sewing_identity H hm c B b line hI U k X marks he)
  exact ⟨eq.symm ▸ h.const_mul _,h,congrFun eq⟩

end UV.SectorPlane
