import UV.ZeroMaxwellRate

/-! Harmonic readout at a finite set of real Fourier modes, on the
same common probability space. The boundary probe is left unchanged.
Convergence of the partial sums holds in the uniform norm. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.ResumeCurvatureRawBounds UV.RevisionCurvatureDeterminant UV.ContinueCurvatureModes
open scoped Topology Classical ContDiff
namespace UV.HeatLinkMaxwell

variable (S : Finset MeanZeroMode) (X : Sample)

def truncate : Sample := fun i => if i.1 ∈ S then sample X i else 0

theorem truncate_meas : Measurable (truncate S) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 ∈ S
  · simpa only [truncate,if_pos h] using sample_meas i
  · simp only [truncate,if_neg h]
    exact measurable_const

theorem truncate_raw (i : ModeSlot 4) :
    0 ≤ rawWeight (truncate S X) i ∧ rawWeight (truncate S X) i ≤ rawWeight (sample X) i := by
  have h := rawRegularization_nonneg i.1
  refine ⟨mul_nonneg h (abs_nonneg _),mul_le_mul_of_nonneg_left ?_ h⟩
  by_cases hi : i.1 ∈ S <;> simp [truncate,hi]

theorem truncate_regular : sample (truncate S X) = truncate S X := by
  have h := (sample_summable X).of_nonneg_of_le
    (fun i => (truncate_raw S X i).1) (fun i => (truncate_raw S X i).2)
  exact if_pos (show truncate S X ∈ regularSet from h.tsum_ofReal_ne_top.lt_top)

theorem truncate_size : chordSize (truncate S X) ≤ chordSize X := by
  have h := (sample_summable X).of_nonneg_of_le
    (fun i => (truncate_raw S X i).1) (fun i => (truncate_raw S X i).2)
  simp only [chordSize,truncate_regular]
  exact add_le_add le_rfl (h.tsum_le_tsum (fun i => (truncate_raw S X i).2) (sample_summable X))

theorem truncate_weight (a s : ℝ) :
    fieldWeight a s (truncate S X) ≤ fieldWeight a s X := by
  have h : 0 ≤ 1+16*|s| * (8 * (Nat.factorial 12:ℝ) / a^12) := by positivity
  exact mul_le_mul_of_nonneg_left (truncate_size S X) h

theorem truncate_read (a : ℝ) (u : UnitVector OSFourSpace) (k : MeanZeroMode) :
    readCoefficient a k u (truncate S X) = if k ∈ S then readCoefficient a k u X else 0 := by
  simp only [readCoefficient,truncate_regular]
  by_cases hk : k ∈ S <;> simp [rawCoefficient,compressedGaussianPhoton,truncate,slot,hk]

theorem truncate_component (a : ℝ) (u : UnitVector OSFourSpace) :
    component a u (truncate S X) = ∑ k ∈ S, term a u X k := by
  unfold component
  rw [tsum_eq_sum (s:=S) (fun k hk => by rw [term,truncate_read,if_neg hk,zero_smul])]
  exact Finset.sum_congr rfl fun k hk => by rw [term,truncate_read,if_pos hk]; rfl

theorem truncate_cover (a : ℝ) (u : UnitVector OSFourSpace) (x : OSFourSpace) :
    component a u (truncate S X) (coverPoint x) = ∑ k ∈ S, readCoefficient a k u X * modeOnCover k x := by
  rw [truncate_component]
  simp only [ContinuousMap.sum_apply,term,ContinuousMap.smul_apply,realTorusMode_cover_eq,smul_eq_mul]

variable {a : ℝ} (ha : 0 < a) (s : ℝ)

include ha in
theorem component_limit (u : UnitVector OSFourSpace) :
    Tendsto (fun S => component a u (truncate S X)) atTop (𝓝 (component a u X)) := by
  simp_rw [truncate_component]
  exact (term_summable ha u X).of_norm.hasSum

include ha in
theorem field_limit (x : OSFourSpace) :
    Tendsto (fun S => field s a (truncate S X) x) atTop (𝓝 (field s a X x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  exact ((ContinuousMap.evalCLM ℝ (coverPoint x)).continuous.continuousAt.tendsto.comp
    (component_limit X ha (osAxis i))).const_mul s

end UV.HeatLinkMaxwell