import UV.InvariantMassPreparation
import Mathlib.MeasureTheory.Integral.Pi

/-! Countably many spinless rest channels with independent normal preparations.
Channel n has n+2 massive constituents and n+1 independent relative momenta. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped ENNReal
namespace UV.InvariantMass

abbrev Relative (n : ℕ) := Fin (n+1) → Spatial
abbrev Channels := Σ n : ℕ, Relative n

def singleLaw (L : ℝ) : Measure Spatial := volume.withDensity
  (fun k => ENNReal.ofReal (profile L k^2 / ∫ p, profile L p^2))

theorem single_normalized {L : ℝ} (hL : 0<L) : IsProbabilityMeasure (singleLaw L) := by
  have hi := profile_square_integrable hL
  have hp : 0 < ∫ p, profile L p^2 := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).2
    rw [show Function.support (fun p => profile L p^2) = univ from
      eq_univ_iff_forall.mpr (fun p => (sq_pos_of_pos (profile_pos L p)).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  constructor
  rw [singleLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ (fun _ => div_nonneg (sq_nonneg _) hp.le)),
    integral_div,div_self hp.ne',ENNReal.ofReal_one]

def productLaw (L : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin (n+1) => singleLaw L)

private theorem embed_measurable (n : ℕ) : Measurable (Sigma.mk n : Relative n → Channels) :=
  measurable_iff_le_map.mpr (iInf_le (fun j : ℕ => (inferInstance : MeasurableSpace (Relative j)).map (Sigma.mk j)) n)

def channelLaw (L : ℝ) (c : ℕ → ℂ) := Measure.sum (fun n =>
  ENNReal.ofReal (‖c n‖^2) • (productLaw L n).map (Sigma.mk n))

theorem channels_normalized {L : ℝ} (hL : 0<L) {c : ℕ → ℂ} (hc : HasSum (fun n => ‖c n‖^2) 1) :
    IsProbabilityMeasure (channelLaw L c) := by
  letI := single_normalized hL
  haveI (n : ℕ) : IsProbabilityMeasure (productLaw L n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  constructor
  simp only [channelLaw,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    Measure.map_apply (embed_measurable _) MeasurableSet.univ,preimage_univ,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hc.summable,hc.tsum_eq,ENNReal.ofReal_one]

theorem channel_integral (L : ℝ) (c : ℕ → ℂ) (F : Channels → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ x, F x ∂channelLaw L c) = ∑' n, ENNReal.ofReal (‖c n‖^2)*
      ∫⁻ k, F ⟨n,k⟩ ∂productLaw L n := by
  rw [channelLaw,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map hf (embed_measurable n),smul_eq_mul]

/-- The independent momenta can be converted to Jacobi coordinates by any
invertible linear reparametrization. In these coordinates the last momentum
is fixed by exact conservation in the rest frame. -/
def constituentEnergy (m : ℝ) (k : Spatial) := sqrt (m^2+‖k‖^2)

def restEnergy (m : ℝ) {n : ℕ} (k : Relative n) :=
  (∑ i, constituentEnergy m (k i)) + constituentEnergy m (-(∑ i, k i))

abbrev RestChart := ∀ n, Relative n ≃L[ℝ] Relative n

def massSq (J : RestChart) (m : ℝ) (x : Channels) := (restEnergy m (J x.1 x.2))^2

theorem mass_measurable (J : RestChart) (m : ℝ) : Measurable (massSq J m) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun k : Relative n => (restEnergy m (J n k))^2) ⁻¹' s)
  apply Measurable.pow_const _ 2 hs
  unfold restEnergy constituentEnergy
  fun_prop

private theorem mass_le_energy {m : ℝ} (hm : 0<m) (k : Spatial) : m≤constituentEnergy m k := by
  apply (le_sqrt (by positivity) (by positivity)).mpr
  linarith [sq_nonneg ‖k‖]

theorem mass_gap (J : RestChart) {m : ℝ} (hm : 0<m) (x : Channels) : 4*m^2≤massSq J m x := by
  obtain ⟨n,k₀⟩ := x
  let k := J n k₀
  have h : (n+1:ℕ)*m ≤ ∑ i, constituentEnergy m (k i) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => mass_le_energy hm (k i))
  push_cast at h
  have h' : 2*m≤restEnergy m k := by
    unfold restEnergy; nlinarith [mass_le_energy hm (-(∑ i, k i)),mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm.le]
  have := pow_le_pow_left₀ (mul_nonneg zero_le_two hm.le) h' 2
  change _≤(restEnergy m k)^2
  nlinarith

end UV.InvariantMass
