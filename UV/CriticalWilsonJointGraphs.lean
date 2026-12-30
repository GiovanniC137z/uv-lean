import UV.CriticalWilsonJointSections

/-! Joint limit of the finite signed Wick and bordered determinant coefficients over independent charged and photon sets. No sequence of paired cutoffs is fixed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}

abbrev Boxes := Finset TorusMode × Finset MeanZeroMode

theorem charged_cofinal : Tendsto (fun i : Boxes => spinBox i.1) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact spin_exhaust.comp tendsto_fst

theorem photon_cofinal : Tendsto (fun i : Boxes => symmetricModes i.2) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact symmetric_cofinal.comp tendsto_snd

theorem simultaneous_diagrams (h : Fourier B.D J) (n : ℕ) :
    Tendsto (fun i : Boxes => B.diagram v w h t n i.1 i.2) atTop
      (𝓝 (B.series v w h t n)) := by
  have g := B.simultaneous_mean v w t h.insert charged_cofinal photon_cofinal n
  rw [series,(B.charged_graphs v w h t n).limUnder_eq]
  exact g.congr' (.of_forall fun i =>
    (B.graph_equals v w t n i.1 i.2 (J:=J) _ (B.marked_words v w t n i.1 i.2 h).choose_spec).symm)

theorem simultaneous_density (G : Ground) (h : Fourier B.D J) (n : ℕ) :
    Tendsto (fun i : Boxes => G.rho t • B.diagram v w h t n i.1 i.2) atTop
      (𝓝 ((n.factorial:ℝ)⁻¹ • iteratedDeriv n (B.radial v w G J t) 0)) := by
  rw [← B.radial_graphs v w h G]
  exact (B.simultaneous_diagrams v w t h n).const_smul _

end UV.CriticalWilson.Chords
