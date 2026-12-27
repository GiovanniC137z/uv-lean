import UV.ZeroHarmonics
import UV.ZeroSignedWick

/-! Combine the two real quadratures at each signed momentum before
Wick contraction. The harmonic readout multiplies just the interaction
marks. Boundary tests will use the same letters without that factor. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.CellSpectrum UV.HeatLinkMarks UV.RelativeSoft
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.FurtherCurvatureShell UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
namespace UV.HeatLinkMaxwell

set_option maxHeartbeats 1500000

open private norm_phaseVector from UV.ContinueCurvatureModes

variable (S : Finset MeanZeroMode)

def reversal : symmetricModes S ≃ symmetricModes S where
  toFun k := ⟨reflectMode k.val,symmetric_mem k.property⟩
  invFun k := ⟨reflectMode k.val,symmetric_mem k.property⟩
  left_inv k := Subtype.ext (reflect_twice k.val)
  right_inv k := Subtype.ext (reflect_twice k.val)

theorem turn_sum {A : Type} [AddCommMonoid A] (f g : symmetricModes S → A) :
    ∑ k, (f k + g k) = ∑ k, (f k + g (reversal S k)) := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,(reversal S).sum_comp]

abbrev Letter := Fin 4 × ↥(symmetricModes S)

def axisOf (i : Letter S) := osAxis i.1

def waveOf (i : Letter S) := signedMode i.2.val true

def coordinate (i : Letter S) := signal i.2.val (axisOf S i)

def pairValue (i j : Letter S) : ℂ :=
  if reflectMode i.2.val = j.2.val then tensor i.2.val (axisOf S i) (axisOf S j) else 0

theorem letter_law : WickLaw (coordinate S) (pairValue S) :=
  signal_law (fun i : Letter S => i.2.val) (axisOf S)

def attenuated (a s : ℝ) (X : Sample) (i : Letter S) : ℂ :=
  ((s * exp (-a * ‖(waveOf S i:OSFourSpace)‖):ℝ):ℂ) * coordinate S i (sample X)

theorem opposed_wave (k : MeanZeroMode) :
    signedMode (reflectMode k) false = signedMode k true := by
  simp [signedMode,reflectMode]

theorem wave_length (i : Letter S) :
    ‖(waveOf S i:OSFourSpace)‖ = latticeFrequency i.2.val := by
  rw [waveOf,signed_value,if_pos rfl,norm_phaseVector]

theorem signed_field {a : ℝ} (ha : 0 < a) (s : ℝ) (X : Sample) :
    PlaneField (fieldBound ha s (truncate (symmetricModes S) X)) (axisOf S) (waveOf S)
      (attenuated S a s X) := by
  intro x z
  rw [finite_field (symmetricModes S) ha s X x z]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  rw [turn_sum S]
  apply Finset.sum_congr rfl
  intro k _
  have he : (reversal S k).val = reflectMode k.val := rfl
  simp only [attenuated,wave_length]
  simp only [amplitude,direction,transfer,readCoefficient,he,opposed_wave,reflect_length,
    coordinate,axisOf,waveOf,signal,Complex.ofReal_mul]
  ring

theorem signed_pair_value (i j : Letter S) :
    pairValue S i j = if waveOf S i = -waveOf S j then
      ((wilsonTransverseEntry (axisOf S i) (axisOf S j) (waveOf S i) /
        ‖(waveOf S i:OSFourSpace)‖^2:ℝ):ℂ) else 0 := by
  have ht (r : Letter S) : (waveOf S r:OSFourSpace) = phaseVector r.2.val :=
    (signed_value _ true).trans (if_pos rfl)
  have hiff : waveOf S i = -waveOf S j ↔ reflectMode i.2.val = j.2.val := by
    rw [← neg_eq_iff_eq_neg,Subtype.ext_iff,Submodule.coe_neg,ht,ht,← reflect_point]
    constructor
    · intro h
      apply Subtype.ext
      funext r
      have hr := congrArg (fun x : OSFourSpace => x r) h
      simpa [phaseVector] using hr
    · intro h
      rw [h]
  simp only [pairValue,tensor,hiff,ht]

end UV.HeatLinkMaxwell