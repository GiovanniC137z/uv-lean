import UV.HeatLinkMaxwellModes
import UV.HeatLinkPeriodicGauge
import Mathlib.LinearAlgebra.Basis.SMul

/-! Harmonic Maxwell readout on the standard four-torus. Winding
periods and signed real Haar modes use the same period 2π. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Topology ContDiff
namespace UV.HeatLinkMaxwell

def term (r : ℝ) (u : UnitVector OSFourSpace) (X : Sample) (k : MeanZeroMode) : ContinuousField :=
  readCoefficient r k u X • realTorusMode k

def component (r : ℝ) (u : UnitVector OSFourSpace) (X : Sample) : ContinuousField := ∑' k, term r u X k

theorem term_summable {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) :
    Summable (fun k => ‖term r u X k‖) := by
  have hc : Summable (fun k => |readCoefficient r k u X|) := by simpa only [pow_zero,one_mul] using coefficient_summable hr 0 u X
  apply (hc.mul_right (sqrt 2)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (realTorusMode_norm_bound k) (abs_nonneg _)

theorem component_mode {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) (k : MeanZeroMode) :
    fourierHaarReadout k (component r u X)=readCoefficient r k u X := by
  classical
  rw [component,(fourierHaarReadout k).map_tsum (term_summable hr u X).of_norm]
  simp only [term,map_smul, fourierHaarReadout_realTorusMode,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single k (fun l hl => if_neg (Ne.symm hl)),if_pos rfl]

theorem harmonic_mode_covariance {r : ℝ} (hr : 0<r) (u v : UnitVector OSFourSpace) (k : MeanZeroMode) :
    (∫ X, fourierHaarReadout k (component r u X)*fourierHaarReadout k (component r v X) ∂commonGaussian 4) =
      exp (-2*r*latticeFrequency k)*(WilsonPhotonPolarizations.mk u v).maxwell (fun _ => 1) (phaseVector k) := by
  have he : exp (-r*latticeFrequency k)*exp (-r*latticeFrequency k)=exp (-2*r*latticeFrequency k) := by
    rw [←exp_add]; congr 1; ring
  simp_rw [component_mode hr]
  calc
    _ = ∫ X, exp (-2*r*latticeFrequency k)*(rawCoefficient k u X*rawCoefficient k v X) ∂commonGaussian 4 := by
      apply integral_congr_ae
      filter_upwards [regular_ae] with X hX
      simp only [readCoefficient,sample,if_pos hX,←he]; ring
    _ = _ := by rw [integral_const_mul,raw_covariance]

theorem component_on_cover {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) (x : OSFourSpace) :
    component r u X (coverPoint x) = ∑' k, readCoefficient r k u X • modeOnCover k x := by
  have h := (ContinuousMap.evalCLM ℝ (coverPoint x)).map_tsum (term_summable hr u X).of_norm
  change (∑' k,term r u X k) (coverPoint x) = ∑' k, term r u X k (coverPoint x) at h
  simpa only [component,term,ContinuousMap.smul_apply,realTorusMode_cover_eq] using h

theorem component_smooth {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) :
    ContDiff ℝ ∞ (fun x => component r u X (coverPoint x)) := by
  simp_rw [component_on_cover hr]
  let c := fun k => readCoefficient r k u X
  let M := fun (q : ℕ) (k : MeanZeroMode) => sqrt 2*(latticeFrequency k^q*|c k|)
  apply contDiff_tsum (fun k => (modeOnCover_contDiff k ∞).const_smul (c k)) (v := M)
    (fun q _ => (coefficient_summable hr q u X).mul_left _)
  intro q k x _
  rw [iteratedFDeriv_const_smul_apply' (modeOnCover_contDiff k q).contDiffAt,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mode_derivative_norm_bound q k x) (abs_nonneg _)).trans_eq (by dsimp [M]; ring)

def periodBasis : NormalReciprocalBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul
  (fun _ => Units.mk0 (2*π) (by positivity))

theorem cover_period (w : NormalReciprocalLattice periodBasis) (x : OSFourSpace) :
    coverPoint ((w:OSFourSpace)+x)=coverPoint x := by
  have h (v : OSFourSpace) (hv : v ∈ NormalReciprocalLattice periodBasis) :
      ∀ j : Fin 4, ((v j : ℝ) : AddCircle (2*π))=0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv; intro j
      by_cases hij : i=j
      · subst j; simp [periodBasis,Module.Basis.unitsSMul_apply,Units.smul_def,EuclideanSpace.basisFun_apply,AddCircle.coe_period]
      · simp [periodBasis,Module.Basis.unitsSMul_apply,Units.smul_def,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,Ne.symm hij]
    | zero => intro j; simp
    | add v z _ _ hv hz => intro j; simp only [PiLp.add_apply,AddCircle.coe_add,hv,hz,add_zero]
    | smul n v _ hv => intro j; simp only [PiLp.smul_apply,AddCircle.coe_zsmul,hv,smul_zero]
  funext j
  simp only [coverPoint,PiLp.add_apply,AddCircle.coe_add,h w w.property,zero_add]

/-- Independent Gaussian coordinates are taken in the four unit chart
axes. The scalar converts normalized Haar modes to the chosen volume convention. -/
def field (s r : ℝ) (X : Sample) (x : OSFourSpace) : OSFourSpace :=
  WithLp.toLp 2 (fun i => s*component r (osAxis i) X (coverPoint x))

theorem field_periodic (s r : ℝ) (X : Sample) : HeatLinkMarks.LatticePeriodic periodBasis (field s r X) := by
  intro w x; simp only [field,cover_period]

theorem field_smooth (s : ℝ) {r : ℝ} (hr : 0<r) (X : Sample) : ContDiff ℝ ∞ (field s r X) := by
  apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 4 => ℝ)).comp
  exact contDiff_pi.mpr (fun i => contDiff_const.mul (component_smooth hr (osAxis i) X))

end UV.HeatLinkMaxwell
