import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboPhysicalModes

/-! The boundary observable, including its transverse projection, and the inverse Maxwell quadratic form have the same isonormal coefficients. There is no readout factor on the measured photon. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
abbrev Probe := MeanZeroMode → V
def Transverse (f : Probe) := ∀ k : MeanZeroMode, ⟪phaseVector k,f k⟫=0
def normPrice (R : ℝ) (f : Probe) (k : MeanZeroMode) := ‖f k‖^2/‖momentum R k‖^2
def inverseMaxwell (R : ℝ) (f : Probe) := ∑' k,normPrice R f k
def probeSlots (R : ℝ) (f : Probe) (i : ModeSlot 4) :=
  if i.2.1=0 then (R/latticeFrequency i.1)*(f i.1) i.2.2 else 0
def smeared (R : ℝ) (f : Probe) := isonormal normalized_law (probeSlots R f)

variable {R : ℝ} (hr : 0<R) {f : Probe}
include hr
theorem price_norm (k : MeanZeroMode) :
    normPrice R f k = (R/latticeFrequency k)^2*‖f k‖^2 := by
  rw [normPrice,momentum_norm hr,div_eq_inv_mul,←inv_pow,inv_div]

theorem price_le (k : MeanZeroMode) : normPrice R f k≤R^2*‖f k‖^2 := by
  rw [price_norm hr]
  have h := frequency_ge_one k
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hr.le (zero_le_one.trans h)) (div_le_self hr.le h) _)
    (sq_nonneg _)

theorem finite_free (hf : Summable (fun k => ‖f k‖^2)) :
    Summable (normPrice R f) :=
  (hf.mul_left (R^2)).of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (price_le hr)

theorem slot_sum (k : MeanZeroMode) :
    (∑ j : Fin 2 × Fin 4, probeSlots R f (k,j)^2)=normPrice R f k := by
  rw [price_norm hr,Fintype.sum_prod_type,Finset.sum_eq_single (0:Fin 2)]
  · simp only [probeSlots,if_true,mul_pow,←Finset.mul_sum,EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs,sq_abs]
  · intro j _ hj
    simp [probeSlots,hj]
  · simp

theorem gaussian_price (hf : Summable (normPrice R f)) :
    Summable (fun i => probeSlots R f i^2) ∧
      (∑' i,probeSlots R f i^2)=inverseMaxwell R f := by
  have h (k : MeanZeroMode) :
      (∑' j : Fin 2 × Fin 4,probeSlots R f (k,j)^2)=normPrice R f k := by
    rw [tsum_fintype,slot_sum hr]
  have ht : Summable (fun i => probeSlots R f i^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => summable_of_finite_support (Set.toFinite _),by simpa only [h] using hf⟩
  exact ⟨ht,ht.tsum_prod.trans (tsum_congr h)⟩

theorem exact_free_norm (hf : Summable (normPrice R f)) :
    ‖smeared R f‖^2=inverseMaxwell R f :=
  (isonormal_sq normalized_law _ (gaussian_price hr hf).1).trans (gaussian_price hr hf).2

omit hr in
theorem projected_read (ht : Transverse f) (R : ℝ) (k : MeanZeroMode) (X : Sample) :
    ⟪f k,boundary R k X⟫ =
      ∑ j : Fin 2 × Fin 4, probeSlots R f (k,j)*standardized X (k,j) := by
  have ht' : (ℝ ∙ phaseVector k)ᗮ.starProjection (f k)=f k :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ht k))
  rw [boundary,boundaryVector,real_inner_smul_right,real_inner_smul_right,
    ←Submodule.inner_starProjection_left_eq_right,ht',frequency_norm,Fintype.sum_prod_type,
    Finset.sum_eq_single (0:Fin 2)]
  · simp only [probeSlots,if_true,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
      PiLp.toLp_apply,Finset.mul_sum,standardized,slot]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro j _ hj
    simp [probeSlots,hj]
  · simp

end UV.SlabPhoton.Harmonics
