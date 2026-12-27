import UV.ZeroVacuumRate
import UV.ZeroMinorRate
import UV.ChordMaxwellBound
import UV.HeatLinkChargeContinuity

/-! One Maxwell sample controls the entire charged source. The
background estimate follows directly from the harmonic Fourier sum. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.ChargeGrowth UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
open UV.RelativeSoft UV.CellSpectrum
open scoped ContDiff
namespace UV.HeatLinkMaxwell

open private chordK chordK_nonneg chordComp chord_field from UV.ChordMaxwellBound

variable {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ)

def fieldWeight (a s : ℝ) (X : Sample) := (1+16*|s| * chordK a) * chordSize X

theorem field_weight_one (a : ℝ) (X : Sample) : 1 ≤ fieldWeight a s X := by
  have hk := chordK_nonneg a
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (chordSize_one X)

theorem field_weight_moments (a : ℝ) (p : ℕ) :
    Integrable (fun X => fieldWeight a s X ^ p) (commonGaussian 4) := by
  simp only [fieldWeight,mul_pow]
  exact (chord_moments p).const_mul _

def fieldBound (X : Sample) : UV.BoundedHop.Field where
  A := field s a X
  ha := (field_smooth s ha X).continuous
  M := fieldWeight a s X
  hm := zero_le_one.trans (field_weight_one s a X)
  hb := by
    intro z
    have h := chord_field s ha zero_lt_one X (by decide : 0 ≤ 6) z
    rw [norm_iteratedFDeriv_zero,mul_one] at h
    apply h.trans
    have hx := zero_le_one.trans (chordSize_one X)
    unfold chordComp fieldWeight
    rw [inv_one,one_pow]
    linarith

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))

theorem fixed_weight_jets (m : ℝ) :
    Jets (fieldWeight a s) (fun X t => (fixedWeight d ha s t m X : ℂ)) := by
  let D := ChordFrame.ofBasis periodBasis
  have he (t : ℝ) : fixedWeight d ha s t m = fixedWeight (spinBasis D 2) ha s t m :=
    basis_fixed_weight d ha s t (spinBasis D 2) m
  simp_rw [he]
  exact vacuum_jets D ha m (fieldBound ha s) (field_weight_one s a)
    (field_smooth s ha) (field_periodic s a)

theorem fixed_minor_jets {n : ℕ} (v w : Fin n → SpinSpace periodBasis) :
    Jets (fieldWeight a s) (fun X t => fixedMinor d ha hm s t v w X) :=
  jets_mul (field_weight_one s a) (fixed_weight_jets ha s d m)
    (minor_jets periodBasis ha hm (fieldBound ha s) (field_periodic s a)
      (field_weight_one s a) v w)

end UV.HeatLinkMaxwell