import UV.ZeroShiftScore
import UV.HeatLinkShiftedField

/-! Cameron–Martin coordinates of an undressed Maxwell reading.
There is one factor of 1/2 because the independent real slots
have variance 1/2. -/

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

variable (k : MeanZeroMode) (u : UnitVector V)

def scoreMode (i : ModeSlot 4) : ℝ :=
  if i.1=k ∧ i.2.1=0 then sqrt 2 / 2 * compressedMaxwellWeight (fun _ => 1) (D.mom k) u i.2.2
  else 0

theorem score_support (i : ModeSlot 4)
    (hi : i ∉ ({k} : Finset MeanZeroMode) ×ˢ Finset.univ) :
    scoreMode D k u i = 0 := by
  have h : i.1 ≠ k := fun h => hi (Finset.mem_product.mpr
    ⟨Finset.mem_singleton.mpr h,Finset.mem_univ _⟩)
  simp [scoreMode,h]

theorem score_sum (X : Sample) :
    HasSum (fun i => scoreMode D k u i * X i) (raw D k u X / 2) := by
  have h (i : ModeSlot 4) (hi : i ∉ ({k} : Finset MeanZeroMode) ×ˢ Finset.univ) :
      scoreMode D k u i * X i = 0 := by rw [score_support D k u i hi,zero_mul]
  refine (summable_of_ne_finset_zero h).hasSum_iff.mpr ?_
  rw [tsum_eq_sum h,Finset.sum_product]
  simp [Fintype.sum_prod_type,scoreMode,raw,compressedGaussianPhoton,slot,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {D} {q : ℝ} (F : Standing D q)

def scoreWave (i : ModeSlot 4) :=
  F.c * scoreMode D F.k F.u i + F.d * scoreMode D F.l F.v i

theorem wave_score : Score (scoreWave F) (reading F) := by
  refine ⟨reading_meas F,?_,?_⟩
  · apply summable_of_ne_finset_zero (s:=modes F ×ˢ Finset.univ)
    intro i hi
    have hab : i.1 ∉ modes F := fun he => hi (Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩)
    simp only [modes,Finset.mem_insert,Finset.mem_singleton,not_or] at hab
    simp [scoreWave,scoreMode,hab.1,hab.2]
  · apply ae_of_all
    intro X
    have ht := ((score_sum D F.k F.u X).mul_left F.c).add ((score_sum D F.l F.v X).mul_left F.d)
    have hu : HasSum (fun i => scoreWave F i * X i) (reading F X / 2) := by
      simpa only [scoreWave,reading,add_mul,mul_assoc,add_div,mul_div_assoc] using ht
    exact hu.comp readoutSlots_cofinal

end UV.RelativeSoft.FlatPhoton