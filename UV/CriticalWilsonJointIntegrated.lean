import UV.CriticalWilsonJointFubini

/-! Integrating a finite signed Wick sum at the common depth first, then exhausting both internal mode sets, yields the same coefficients as the iterated Fourier construction. -/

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
variable (G : Ground)
local notation "Z" => (DepthPoint × Sample)
local notation "ν" => (volume : Measure DepthPoint)

variable (h : Fourier B.D J)

def compressed (i : Boxes) (n : ℕ) :=
  ∫ t : DepthPoint, G.rho t • B.diagram v w h t n i.1 i.2

theorem sampleBox_mean (n : ℕ) (i : Boxes) :
    (∫ X, B.sampleBox v w G J n i (t,X) ∂μ) =
      G.rho t • B.diagram v w h t n i.1 i.2 := by
  rw [diagram,B.graph_equals v w t n i.1 i.2 (J:=J) _
    (B.marked_words v w t n i.1 i.2 h).choose_spec]
  simp only [boxMean,sampleBox,integral_smul]

theorem compressed_int (gap : 2*B.α < G.d-1) (i : Boxes) (n : ℕ) :
    Integrable (fun t => G.rho t • B.diagram v w h t n i.1 i.2) ν := by
  simp_rw [←B.sampleBox_mean v w _ G h]
  exact (B.sampleBox_int v w G gap h.insert n i).integral_prod_left

theorem compressed_eq (gap : 2*B.α < G.d-1) (i : Boxes) (n : ℕ) :
    B.compressed v w G h i n = ∫ z, B.sampleBox v w G J n i z ∂totalLaw := by
  refine Eq.trans ?_ (integral_prod _ (B.sampleBox_int v w G gap h.insert n i)).symm
  simp only [compressed,B.sampleBox_mean v w _ G h]

theorem compressed_limit (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i => B.compressed v w G h i n) atTop (𝓝 (B.jet v w G J n)) := by
  simp_rw [B.compressed_eq v w G h gap]
  exact B.simultaneous_average v w G gap h.insert n


theorem jet_eq_bare (gap : 2*B.α < G.d-1) :
    B.jet v w G J = B.bare v w h G := by
  funext n
  rw [jet,←(B.origin_integrable v w G gap h.insert n).2.2,derivative,bare]
  simp_rw [B.radial_graphs v w h G]
  rw [integral_smul]

theorem simultaneous_bare (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i => B.compressed v w G h i n) atTop (𝓝 (B.bare v w h G n)) := by
  rw [←B.jet_eq_bare v w G h gap]
  exact B.compressed_limit v w G h gap n

end UV.CriticalWilson.Chords
