import UV.HeatBulkForms

/-! Every square-summable Maxwell direction defines an actual smooth harmonic extension. Undo the sample variance one-half before applying the physical Fourier map. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (u : Sample) (hu : Summable fun i => u i ^ 2)

def raw (u : Sample) : Sample := fun i => u i / √2
def free (u : Sample) := ∑' i, u i^2
def chargeCost (a R : ℝ) (u : Sample) (i : ModeSlot 4) := screen a R i.1 ^ 2 * u i ^ 2
def filtered (a R : ℝ) (u : Sample) := ∑' i, chargeCost a R u i

theorem free_nn : 0 ≤ free u := tsum_nonneg fun _ => sq_nonneg _
theorem chargeCost_nn (i : ModeSlot 4) : 0 ≤ chargeCost a R u i :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem slot_read (s : Finset MeanZeroMode) (i : Slots s) :
    cut s (raw u) i = u (embed s i) := by
  simp only [cut,standardized,raw]
  field_simp

include hu
theorem raw_regular : raw u ∈ regularSet := by
  have h : Summable fun i : ModeSlot 4 => rawRegularization i.1 := by
    apply (summable_prod_of_nonneg (fun i : ModeSlot 4 => rawRegularization_nonneg i.1)).2
    refine ⟨fun _ => summable_of_finite_support (Set.toFinite _),?_⟩
    simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
    exact rawRegularization_summable.mul_left _
  have hh : Summable (rawWeight (raw u)) := by
    apply (h.mul_right (√(free u) / √2)).of_nonneg_of_le
      (fun _ => mul_nonneg (rawRegularization_nonneg _) (abs_nonneg _))
    intro i
    have x : u i ^ 2 ≤ free u := hu.le_tsum i (fun _ _ => sq_nonneg _)
    simp only [raw,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (rawRegularization_nonneg _)
    exact div_le_div_of_nonneg_right ((Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt x)) (sqrt_nonneg _)
  exact hh.tsum_ofReal_ne_top.lt_top

include hr ha

omit hu in
theorem attenuation (i : ModeSlot 4) : chargeCost a R u i ≤ u i ^ 2 := by
  have g : 0 ≤ latticeFrequency i.1 := by rw [←frequency_norm];exact norm_nonneg _
  have y : screen a R i.1 ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) g)
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [show 0<screen a R i.1 from exp_pos _])

theorem cost_sum : Summable (chargeCost a R u) :=
  hu.of_nonneg_of_le (chargeCost_nn u) (attenuation hr ha u)

theorem contraction : filtered a R u ≤ free u :=
  (cost_sum hr ha u hu).tsum_le_tsum (attenuation hr ha u) hu


end UV.HeatBulk.Variation
