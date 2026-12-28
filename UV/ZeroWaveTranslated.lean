import UV.ZeroWaveShift

/-! The two Fourier components are evaluated on the same sample.
The deterministic translation is made on the boundary variables,
before the field is harmonically extended. -/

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

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

variable {D} {q : ℝ} (F : Standing D q) (t : ℝ) {r : ℝ} (hr : 0 < r)

theorem regular_translate : ∀ᵐ X ∂commonGaussian 4,
    X ∈ regularSet ∧ translate (scoreWave F) t X ∈ regularSet := by
  have h : ∀ᵐ Z ∂(commonGaussian 4).map (translate (scoreWave F) t), Z ∈ regularSet := by
    rw [translation _ _ (wave_score F)]
    exact (withDensity_absolutelyContinuous _ _).ae_le regular_ae
  exact regular_ae.and ((ae_map_iff (translate_meas _ _).aemeasurable regular_meas).mp h)

include hr in
theorem component_shift (X : Sample) (hx : X ∈ regularSet)
    (hy : translate (scoreWave F) t X ∈ regularSet) (i : Fin 4) :
    component D r (osAxis i) (translate (scoreWave F) t X) =
      component D r (osAxis i) X + (t*responseStep q r) • waveProfile F i := by
  let Y := translate (scoreWave F) t X
  let L := fun k => term D r (osAxis i) Y k - term D r (osAxis i) X k
  have hh : HasSum L (component D r (osAxis i) Y - component D r (osAxis i) X) :=
    (term_summable D hr _ Y).of_norm.hasSum.sub (term_summable D hr _ X).of_norm.hasSum
  have he (k : MeanZeroMode) :
      L k = (t*responseStep q r) •
        ((if k = F.k then (F.c*F.u.val i) • realTorusMode F.k else 0) +
         (if k = F.l then (F.d*F.v.val i) • realTorusMode F.l else 0)) := by
    simp only [L,Y,term,read,sample,if_pos hx,if_pos hy,raw_translated]
    by_cases hu : k=F.k <;> by_cases hv : k=F.l
    · simp only [if_pos hu,if_pos hv]
      simp only [←hu,←hv,responseStep,
        show ‖D.mom k‖=q from hu.symm ▸ F.left]
      module
    · simp only [if_pos hu,if_neg hv]
      simp only [←hu,responseStep,
        show ‖D.mom k‖=q from hu.symm ▸ F.left]
      module
    · simp only [if_neg hu,if_pos hv]
      simp only [←hv,responseStep,
        show ‖D.mom k‖=q from hv.symm ▸ F.right]
      module
    · simp [hu,hv]
  have hs (k : MeanZeroMode) (a : ContinuousField) :
      HasSum (fun j => if j=k then a else 0) a := hasSum_ite_eq k a
  apply sub_eq_iff_eq_add'.mp
  apply hh.unique
  exact (((hs F.k ((F.c*F.u.val i) • realTorusMode F.k)).add
    (hs F.l ((F.d*F.v.val i) • realTorusMode F.l))).const_smul (t*responseStep q r)).congr_fun
      (fun k => he k)

def standingProfile (x : V) :=
  (F.c*modeOnCover F.k (pull D x)) • F.u.val + (F.d*modeOnCover F.l (pull D x)) • F.v.val

include hr in
theorem field_translated (s : ℝ) :
    ∀ᵐ X ∂commonGaussian 4, ∀ x,
      field D s r (translate (scoreWave F) t X) x =
        field D s r X x + (s * (t*responseStep q r)) • standingProfile F x := by
  filter_upwards [regular_translate F t] with X hx
  intro x
  ext i
  change s * (component D r (osAxis i) _ (coverPoint (pull D x))) =
    s * (component D r (osAxis i) X (coverPoint (pull D x))) + _ * standingProfile F x i
  rw [component_shift F t hr X hx.1 hx.2]
  simp only [waveProfile,standingProfile,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,realTorusMode_cover_eq,PiLp.add_apply,PiLp.smul_apply]
  ring

end UV.RelativeSoft.FlatPhoton