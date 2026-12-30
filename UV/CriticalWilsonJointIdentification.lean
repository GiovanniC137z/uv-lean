import UV.CriticalWilsonJointVariation
import UV.CriticalWilsonJointVariable

/-! Simultaneous approximation of every coefficient by finite signed Wick diagrams for the original shifted Wilson source. Internal charged modes, transverse modes, external modes and external probe powers are four independent finite sets. The order in electric charge is fixed. -/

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

open JointSource

def JointSeries (J : Sample → ℂ) (C R : ℕ → ℂ) : Prop :=
  ∃ (P : Parts → Sample → ℂ) (f : ∀ S, Fourier B.D (P S)),
    (∀ X, Tendsto (fun S => P S X) atTop (𝓝 (J X))) ∧
    (∀ i, 1 ≤ (B.finiteFree G i 0).re ∧ (B.finiteFree G i 0).im = 0) ∧
    ∀ n, Tendsto (fun i : Boxes × Parts => B.compressed v w G (f i.2) i.1 n)
      atTop (𝓝 (C n)) ∧
      Tendsto (fun i : Boxes × Parts => B.dividedBox v w G (f i.2) i.1 n)
        atTop (𝓝 (R n))

theorem joint_series (gap : 2*B.α < G.d-1) (h : JointSource.Approx B.D J) :
    B.JointSeries v w G J (B.jet v w G J) (B.quotientJet v w G J) := by
  obtain ⟨P,U,f,u,p,k⟩ := h
  exact ⟨P,f,k,B.finiteFree_positive G gap,B.variable_limit v w G P U f u p k gap⟩

variable {I : Type} [Fintype I] (P : Modes.Input B.D I) (L : List (I → ℝ))

theorem mixed_origin (a : B.Admitted G) (x : I → ℝ) :
    ∃ C R : ℕ → ℂ, B.OriginLaw v w G (varyMany L P.family.change x) C R
      (B.varied v w G P.family L x) (B.relative v w G P.family L x) ∧
      B.JointSeries v w G (varyMany L P.family.change x) C R := by
  have d := B.variation_change v w G P.family a L x
  rw [d.1,d.2]
  exact ⟨_,_,B.charge_jet v w G a ((P.family.lawful.many L).insert x),
    B.joint_series v w G (B.graph_gap G a) (approx_mixed P L x)⟩

theorem finite_mixed (a : B.Admitted G) (f : P.Finite) (n : ℕ) (p : B.RegularOrder G n) :
    let h := P.family.fixed_variations (P.fixed f) L
    Tendsto (fun i => B.compressed v w G h i n)
      atTop (𝓝 (response (B.varied v w G P.family L 0) n)) ∧
    Tendsto (fun i => B.dividedBox v w G h i n)
      atTop (𝓝 (response (B.relative v w G P.family L 0) n)) := by
  have d := B.variation_change v w G P.family a L 0
  rw [d.1,d.2]
  exact B.simultaneous_fixed v w G (P.family.fixed_variations (P.fixed f) L) a n p

end UV.CriticalWilson.Chords
