import UV.PhotonLimitWindowMass
import UV.PhotonLimitBand

/-! Pull the lower estimate back to the actual positive Laplace measure. Squaring comes with the factor 2E, hence the 1/k in the lower bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

open UV.PhotonLimit.Spectral Real
variable {a k δ : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]

def interval (a k : ℝ) := Ioo (√a*k) (k/√a)

theorem preimage (hk : 0 < k) (ha : 0 < a) {E : ℝ} (he : 0 ≤ E) :
    E^2 ∈ window a (k^2) ↔ E ∈ interval a k := by
  have hp := Real.sqrt_pos.mpr ha
  have hl : (√a*k)^2 = a*k^2 := by rw [mul_pow,Real.sq_sqrt ha.le]
  have hh : (k/√a)^2 = k^2/a := by rw [div_pow,Real.sq_sqrt ha.le]
  unfold window interval
  rw [mem_Ioo,mem_Ioo,←hl,←hh]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨lt_of_not_ge (fun h => l.not_ge (pow_le_pow_left₀ he h _)),
      lt_of_not_ge (fun h => r.not_ge (pow_le_pow_left₀ (by positivity) h _))⟩
  rintro ⟨l,r⟩
  exact ⟨pow_lt_pow_left₀ l (by positivity) (by decide),pow_lt_pow_left₀ r he (by decide)⟩

theorem original_bound (hk : 0 < k) (ha : 0 < a)
    (hs : ∀ᵐ E ∂μ, 0 ≤ E) :
    (squared μ).real (window a (k^2)) ≤ (2*(k/√a))*μ.real (interval a k) := by
  let S := (fun E : ℝ => E^2) ⁻¹' (window a (k^2))
  have hm : MeasurableSet (window a (k^2)) := measurableSet_Ioo
  have hS : MeasurableSet S := hm.preimage (by fun_prop)
  have he : μ S = μ (interval a k) := by
    apply measure_congr
    filter_upwards [hs] with E hE
    exact propext (preimage hk ha hE)
  have hl : squared μ (window a (k^2)) ≤ ENNReal.ofReal (2*(k/√a)) * μ (interval a k) := by
    rw [squared,Measure.map_apply (by fun_prop) hm,←he,withDensity_apply _ hS,
      ←setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hs] with E hE h
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((preimage hk ha h).mp hE).2.le (by norm_num))
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hl
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hb

theorem original_mass (hk : 0 < k) (hs : ∀ᵐ E ∂μ, 0 ≤ E)
    (hd : 0 ≤ δ) (hw : δ < 1) (h : Comparison (squared μ) k δ) :
    √(ratio δ) * floorMass δ / (2*k) ≤ μ.real (interval (ratio δ) k) := by
  have ha := ratio_pos hd hw
  have hb := (central _ hk (supported μ) hd hw h).trans (original_bound μ hk ha hs)
  have hc := Real.sqrt_pos.mpr ha
  exact (div_le_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left hb hc.le).trans_eq (by field_simp))

end UV.PhotonBand.Window
