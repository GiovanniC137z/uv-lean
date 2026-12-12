import UV.ChordFinishMass
import UV.ChordMaxwellBound

/-! The relative partition with the sampled, zero-mode-fixed transverse
field at the same radius as the charged heat width. The reciprocal spacing
is d, and both d and κ are arbitrary and strictly positive. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

open ChordUnits
attribute [local instance] Measure.Subtype.measureSpace
variable {L κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open UV.HeatLinkMaxwell UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.WeightedRadial UV.WeightedRadialSource UV.HeatLinkGround UV.ExpandedRadialOperator
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.FreeSlopeTip


theorem chart_period : boxBasis (show (0:ℝ)<1 by norm_num)=periodBasis := by
  ext i : 1
  simp [boxBasis,periodBasis,Module.Basis.isUnitSMul_apply,Module.Basis.unitsSMul_apply,Units.smul_def]

theorem physical_period {A : V → V} (hd : 0<d) (h : LatticePeriodic periodBasis A) :
    LatticePeriodic (boxBasis hd) (rescale d A) := by
  rw [←chart_period] at h
  have E : ((cube zero_lt_one).dilate hd).basis = boxBasis hd := by
    ext i : 1
    apply (LinearEquiv.smulOfNeZero ℝ V d hd.ne').injective
    change (LinearEquiv.smulOfNeZero ℝ V d hd.ne') ((LinearEquiv.smulOfNeZero ℝ V d hd.ne').symm
      (boxBasis zero_lt_one i)) = d • boxBasis hd i
    rw [LinearEquiv.apply_symm_apply]
    simp only [boxBasis,Module.Basis.isUnitSMul_apply,smul_smul]
    congr 1
    field_simp
  rw [←E]
  exact periodic (cube zero_lt_one) hd h

/-- Pullback as a one-form from the standard period-2π chart. The physical
harmonic factor at lattice momentum d k is exp(−r d |k|). -/
def sampleField (d s : ℝ) (y : DepthPoint × Sample) :=
  rescale d (UV.HeatLinkMaxwell.field s (d*y.1.val) y.2)

theorem chart_smooth (hd : 0<d) (s : ℝ) (y : DepthPoint × Sample) :
    ContDiff ℝ ∞ (sampleField d s y) := by
  have h := field_smooth s (mul_pos hd y.1.property.1) y.2
  unfold sampleField rescale; fun_prop

theorem chart_meas (hd : 0<d) (s : ℝ) :
    Measurable (Function.uncurry (sampleField d s)) :=
  measurable_const.smul ((field_joint_scale s hd).comp
    (measurable_fst.prodMk ((measurable_const (a:=d)).smul measurable_snd)))

/-- No derivative moment hypotheses on the field are required. The same
real Gaussian product constructs every background at every depth. -/
theorem maxwell (hd : 0<d) (hm : 0<m) (hκ : 0<κ) (s : ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) {a B : ℝ} (ha : 0<a) (hb : 0<B)
    (cap : ∀ r∈Ioc (0:ℝ) 1, u r^2≤B*exp (-a/r^3)) :
    SmoothVacuum (commonGaussian 4) (fun r => u r.val^2) (vacuum (cube hd) κ m (sampleField d s)) := by
  obtain ⟨R,mR,hR,der,hmom⟩ := field_six_control s hd
  obtain ⟨K,H⟩ := density_cap ha hb cap
  exact full_vacuum (cube hd) hm hκ _ (chart_smooth hd s) (chart_meas hd s)
    (fun y => physical_period hd (field_periodic s (d*y.1.val) y.2))
    (fun y => loss d*R y.1 y.2) (measurable_const.mul mR)
    (fun y => one_le_mul_of_one_le_of_one_le (loss_one d) (hR y.1 y.2))
    (fun y => jet_scale (field_smooth s (mul_pos hd y.1.property.1) y.2)
      (hR y.1 y.2) (der y.1 y.2) d)
    (scaled_moment (R:=Function.uncurry R) hmom d)
    ((hu.measurable.comp measurable_subtype_coe).pow_const 2) (half_pos ha) H

/-- The actual minimizing profile and its nonzero-angular Friedrichs
ground vector produce the ordinary relative vacuum at all real charges.
The integral starts at one, stays real and strictly positive, and commutes
with every finite charge derivative. -/
theorem minimizing (hd : 0<d) (hm : 0<m) (hκ : 0<κ) (s : ℝ)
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
      let W := fun e (y : DepthPoint × Sample) => u y.1.val^2 • vacuum (cube hd) κ m (sampleField d s) e y
      let μ := volume.prod (commonGaussian 4)
      let Z := fun e => ∫ y,W e y ∂μ
      Z 0 = 1 ∧ (∀ e, Integrable (W e) μ ∧ 0<(Z e).re ∧ (Z e).im=0) ∧
      ContDiff ℝ ∞ Z ∧ ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
        iteratedDeriv n Z e = ∫ y,iteratedDeriv n (fun v => W v y) e ∂μ := by
  intro q H G
  obtain ⟨u,w,k,B,hu,_,norm,hw,he,rep,least,hk,hB,cap⟩ := ground_density D hC param J
  exact ⟨u,w,hw,he,rep,least,norm,partition norm (maxwell hd hm hκ s hu hk hB cap)⟩

end UV.RelativeSoft.Chord
