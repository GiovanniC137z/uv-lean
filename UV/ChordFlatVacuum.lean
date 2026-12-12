import UV.ChordFinishMass
import UV.ChordFlatBounds

/-! The unexpanded relative determinant with transverse Maxwell readout
on any full-rank period lattice of the locked Euclidean four-plane. -/
noncomputable section
namespace UV.RelativeSoft.FlatPhoton
open UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {m : ℝ}

open UV.RelativeSoft.ChordUnits
attribute [local instance] Measure.Subtype.measureSpace
variable {L κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open UV.HeatLinkMaxwell UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.WeightedRadial UV.WeightedRadialSource UV.HeatLinkGround UV.ExpandedRadialOperator
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.FreeSlopeTip



theorem jet_pull (D : ChordFrame) {A : V → V} (ha : ContDiff ℝ ∞ A) {R : ℝ} (hr : 1≤R)
    (hb : ∀ k : ℕ, k ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ k A z‖ ≤ R)
    (k : ℕ) (hk : k ≤ 6) (z : V) :
    ‖iteratedFDeriv ℝ k (A ∘ pull D) z‖ ≤ loss ‖pull D‖ * R := by
  rw [(pull D).iteratedFDeriv_comp_right (contDiff_infty.mp ha k) z le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_comm (loss _),loss,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (hb k hk _) ((pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)))
    (by positivity) (zero_le_one.trans hr)

def sampled (D : ChordFrame) (s : ℝ) (y : DepthPoint × Sample) := field D s y.1.val y.2

/-- A single sampled field supplies all jets, at the original photon radius.
The scalar s allows either Haar or volume normalization. -/
theorem maxwell (D : ChordFrame) (hm : 0<m) (hκ : 0<κ) (s : ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) {a B : ℝ} (ha : 0<a) (hb : 0<B)
    (cap : ∀ r∈Ioc (0:ℝ) 1, u r^2≤B*exp (-a/r^3)) :
    SmoothVacuum (commonGaussian 4) (fun r => u r.val^2) (vacuum D κ m (sampled D s)) := by
  obtain ⟨R,mR,hR,der,hmom⟩ := chart_six_control D s
  obtain ⟨K,H⟩ := density_cap ha hb cap
  exact full_vacuum D hm hκ _ (fun y => smooth D s y.1.property.1 y.2) (field_joint_measurable D s)
    (fun y => periodic D s y.1.val y.2)
    (fun y => loss ‖pull D‖*R y.1 y.2) (measurable_const.mul mR)
    (fun y => one_le_mul_of_one_le_of_one_le (loss_one _) (hR y.1 y.2))
    (fun y => jet_pull D (chart_smooth D s y.1.property.1 y.2)
      (hR y.1 y.2) (der y.1 y.2))
    (scaled_moment (R:=Function.uncurry R) hmom ‖pull D‖)
    ((hu.measurable.comp measurable_subtype_coe).pow_const 2) (half_pos ha) H

/-- The actual minimizing profile and its nonzero-angular Friedrichs
ground vector produce the ordinary relative vacuum at all real charges.
The integral starts at one, stays real and strictly positive, and commutes
with every finite charge derivative. -/
theorem minimizing (b : NormalReciprocalBasis) (hm : 0<m) (hκ : 0<κ) (s : ℝ)
    {f g : ℝ→ℝ} (D : SourceFiniteCurvatureProfile f g) {C : ℝ}
    (hC : 0<C) (param : ∀ t>0,f (depth C t)=profile C t)
    (J : UV.ChargedBridge.AngularCharge) :
    let q := charge J
    let H := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ→ℝ) (w : H.domain), ‖(w:RealRadialL2)‖=1 ∧ H w=‖G‖⁻¹ • (w:RealRadialL2) ∧
      (∀ᵐ r ∂radialMeasure,(w:RealRadialL2) r=u r) ∧
      (∀ v : H.domain, ‖G‖⁻¹*‖(v:RealRadialL2)‖^2 ≤ inner ℝ (H v) (v:RealRadialL2)) ∧
      (∫ r, u r^2 ∂radialMeasure)=1 ∧
      let W := fun e (y : DepthPoint × Sample) => u y.1.val^2 • vacuum (ChordFrame.ofBasis b) κ m (sampled (ChordFrame.ofBasis b) s) e y
      let μ := volume.prod (commonGaussian 4)
      let Z := fun e => ∫ y,W e y ∂μ
      Z 0 = 1 ∧ (∀ e, Integrable (W e) μ ∧ 0<(Z e).re ∧ (Z e).im=0) ∧
      ContDiff ℝ ∞ Z ∧ ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
        iteratedDeriv n Z e = ∫ y,iteratedDeriv n (fun v => W v y) e ∂μ := by
  intro q H G
  obtain ⟨u,w,k,B,hu,_,norm,hw,he,rep,least,hk,hB,cap⟩ := ground_density D hC param J
  exact ⟨u,w,hw,he,rep,least,norm,partition norm (maxwell (ChordFrame.ofBasis b) hm hκ s hu hk hB cap)⟩

end UV.RelativeSoft.FlatPhoton
