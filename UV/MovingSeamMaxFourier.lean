import UV.MovingSeamMaxFrequency

/-! Bound every interval at once. The length bound and the differentiated-phase bound add to a single factor 1+|ν|, including ν = 0. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

theorem phase_norm (ν : ℝ) : ‖phaseRate ν‖ = |ν| := by
  simp [phaseRate,Complex.norm_real,Real.norm_eq_abs]

theorem time_length {u : ℝ → ℝ} (hc : Continuous u) (ν : ℝ)
    (hx : x ∈ Icc (0:ℝ) T) (hy : y ∈ Icc (0:ℝ) T) (hxy : x ≤ y) :
    ‖intervalAmplitude x y (fun r => (u r:ℂ)) ν‖ ≤ T * height T u := by
  unfold intervalAmplitude
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=height T u) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le hxy] at ht
    rw [norm_mul,UV.opening_fourier_wave_norm,mul_one,Complex.norm_real]
    exact height_ge hc ⟨hx.1.trans ht.1.le,ht.2.trans hy.2⟩
  rw [mul_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hx.1).trans hy.2)
    ((norm_nonneg _).trans (height_ge hc hx))

theorem time_rate {u : ℝ → ℝ} (hc : Continuous u) (ν : ℝ)
    (hx : x ∈ Icc (0:ℝ) T) (hy : y ∈ Icc (0:ℝ) T) :
    |ν| * ‖intervalAmplitude x y (fun r => (u r:ℂ)) ν‖ ≤
      2 * height T u + width T ((phase T ν).against u) := by
  rw [←phase_norm ν,←norm_mul,transform_parts T ν hc]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (width_ge ((phase T ν).against_cont hc) hx hy))
  rw [norm_mul,norm_mul,UV.opening_fourier_wave_norm,UV.opening_fourier_wave_norm,
    one_mul,one_mul,Complex.norm_real,Complex.norm_real,two_mul]
  exact add_le_add (height_ge hc hy) (height_ge hc hx)

def freqDecay (ν : ℝ) := (1+|ν|)⁻¹

theorem freqDecay_pos (ν : ℝ) : 0 < freqDecay ν := by unfold freqDecay; positivity

theorem combine (ht : 0 < T) {u : ℝ → ℝ} (hc : Continuous u) (ν : ℝ) :
    width T (transform ν u) ≤
      freqDecay ν * ((T+2) * height T u + width T ((phase T ν).against u)) := by
  obtain ⟨x,hx,y,hy,hxy,he⟩ := width_at ht (transform_c ν hc)
  rw [he,transform_sub ν hc,freqDecay,le_inv_mul_iff₀ (by positivity)]
  linarith only [time_length hc ν hx hy hxy,time_rate hc ν hx hy]

end UV.MovingChargedDepth.Maximal
