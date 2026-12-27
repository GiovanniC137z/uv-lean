import UV.ZeroCarrierResponse

/-! The two preparations of the measured-photon proposition.
At a fixed photon radius the heat width can be chosen independently.
In the second case the normalized Friedrichs ground profile, the
radial probability and all determinant moments use the same state. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

open UV.RelativeSoft.Chord UV.WilsonCharge
open UV.WeightedRadial UV.WeightedRadialSource UV.ExpandedRadialOperator
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.FreeSlopeTip

variable {D} (C : CarrierCircle D) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)

theorem fixed_width_value (r : DepthPoint) {σ : ℝ} (hσ : 0 < σ)
    (m s e : ℝ) (X : Sample) :
    gibbs D (σ^2/r.val) m s e (r,X) =
      (limUnder atTop (fun q : Finset TorusMode =>
        (1+spinCut (physicalSpin D σ e m (field D s r.val X)) q).det)).re := by
  unfold gibbs vacuum sampled
  rw [div_mul_cancel₀ _ r.property.1.ne',sqrt_sq hσ.le]

include hm in
theorem fixed_width_photon (r : DepthPoint) {σ : ℝ} (hσ : 0 < σ) (s e : ℝ) (b : Bool) :
    SpectralConclusion C (photon C (Measure.dirac r) (σ^2/r.val) m s e b) :=
  measured_photon C _ (depth_atom r) (div_pos (sq_pos_of_pos hσ) r.property.1) hm s e b

include hm hκ

theorem density_photon {u : ℝ → ℝ} (mass : (∫ r, u r^2 ∂radialMeasure) = 1)
    {a B : ℝ} (ha : 0 < a) (hb : 0 < B)
    (cap : ∀ r ∈ Ioc (0:ℝ) 1, u r^2 ≤ B*exp (-a/r^3))
    (s e : ℝ) (b : Bool) :
    SpectralConclusion C (photon C (groundLaw u) κ m s e b) := by
  obtain ⟨hp,h⟩ := ground_law mass ha hb cap
  exact measured_photon C _ h hκ hm s e b

theorem minimizing_photon {f g : ℝ→ℝ} (P : SourceFiniteCurvatureProfile f g) {c : ℝ}
    (hc : 0<c) (param : ∀ t>0, f (depth c t) = profile c t) (J : UV.ChargedBridge.AngularCharge) :
    let q := charge J
    let H := radialOperator P q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green P q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ→ℝ) (w : H.domain), ‖(w:RealRadialL2)‖=1 ∧ H w=‖G‖⁻¹ • (w:RealRadialL2) ∧
      (∀ᵐ r ∂radialMeasure,(w:RealRadialL2) r=u r) ∧
      (∀ v : H.domain, ‖G‖⁻¹*‖(v:RealRadialL2)‖^2 ≤ inner ℝ (H v) (v:RealRadialL2)) ∧
      (∫ r, u r^2 ∂radialMeasure)=1 ∧ IsProbabilityMeasure (groundLaw u) ∧
      ∀ (s e : ℝ) (b : Bool), SpectralConclusion C (photon C (groundLaw u) κ m s e b) := by
  intro q H G
  obtain ⟨u,w,k,B,_,_,mass,hw,he,rep,least,hk,hB,cap⟩ := ground_density P hc param J
  exact ⟨u,w,hw,he,rep,least,mass,(ground_law mass hk hB cap).1,
    density_photon C hm hκ mass hk hB cap⟩

end UV.RelativeSoft.FlatPhoton