import UV.OpticalEndpointHopHarmonic

/-! A single measurable Coulomb density dominates the square at every possible endpoint time, with the Gauss mode deleted. Its carrier integral uses the maximal estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open Gap Hopping.Window

def uniformRow (p:M.Path) (k:Site) : ℝ≥0∞ :=
  if k=0 then 0 else ENNReal.ofReal
    (exp (-(2*(M.a*least p/2)*‖M.momentum k‖))/‖M.momentum k‖^2)

def scalarCover (p:M.Path) (h:Gap.envelope p≠⊤) (z:Photon) :=
  if z.1=0 then (0:ℝ≥0∞) else
    ceiling (M.carrierWindow p h z.1) z.2 * ENNReal.ofReal ((‖M.momentum z.1‖^2)⁻¹)

theorem harmonic_end (p:M.Path) (h:Gap.envelope p≠⊤) (z:Photon)
    {t:ℝ} (a:t∈Icc 0 M.T) :
    M.primitive p t z=intervalAmplitude 0 t (M.carrierWindow p h z.1).f z.2 := by
  unfold primitive scalarEnd intervalAmplitude
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le a.1]
  intro s hs
  have u:s∈Icc 0 M.T:=⟨hs.1,hs.2.trans a.2⟩
  simp only [carrierWindow,wave,M.clip_self u,aperture,(M.moving_readout (p.property _ u)).2,
    neg_mul]

theorem uniform_scalar (p:M.Path) (h:Gap.envelope p≠⊤) (z:Photon)
    {t:ℝ} (a:t∈Icc 0 M.T) :
    ENNReal.ofReal (M.coulomb p t z^2)≤M.scalarCover p h z := by
  unfold coulomb scalarCover
  split
  · simp
  rw [div_pow,div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),M.harmonic_end p h z a]
  exact mul_le_mul' (ceiling_le M.ht _ a _) le_rfl

theorem scalarCover_m (p:M.Path) (h:Gap.envelope p≠⊤) : Measurable (M.scalarCover p h) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases e:k=0
  · simp only [scalarCover,if_pos e]
    exact measurable_const
  simp only [scalarCover,if_neg e]
  exact (ceiling_m _).mul_const _

theorem uniform_carrier (p:M.Path) (h:Gap.envelope p≠⊤) (k:Site) :
    (∫⁻ ν:ℝ,M.scalarCover p h (k,ν)) ≤
      ENNReal.ofReal (maximalC*M.T*(M.peakPrice p)^2)*M.uniformRow p k := by
  by_cases e:k=0
  · simp [scalarCover,e]
  simp only [scalarCover,uniformRow,if_neg e]
  rw [lintegral_mul_const _ (ceiling_m _)]
  refine (mul_le_mul' (maximal M.ht (M.carrierWindow p h k)) le_rfl).trans ?_
  have b:=maximal_nn
  have t:=M.ht
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  simp only [carrierWindow,waveLimit]
  apply le_of_eq
  congr 1
  rw [mul_pow,←exp_nat_mul]
  push_cast
  ring_nf

theorem uniform_rows (p:M.Path) :
    (∑' k,M.uniformRow p k) ≤ ENNReal.ofReal (2*M.AC*peak p) := by
  have r:=least_pos M.ht p
  have d:=M.hd
  have a:=M.ha
  refine (ordered_torus_spatial_chord_budgets M.hd M.gap
    (half_pos (mul_pos a r))).2.trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold AC peak
  field_simp

def scalarCharge (p:M.Path) := maximalC*M.T*(M.peakPrice p)^2*(2*M.AC*peak p)

theorem scalarCharge_nn (p:M.Path) : 0≤M.scalarCharge p := by
  have b:=maximal_nn
  have t:=M.ht
  have a:=M.AC_pos
  have u:=peak_pos M.ht p
  unfold scalarCharge
  positivity

theorem uniform_temporal (p:M.Path) (h:Gap.envelope p≠⊤) :
    (∫⁻ z,M.scalarCover p h z ∂photonLaw) ≤ ENNReal.ofReal (M.scalarCharge p) := by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum (M.uniform_carrier p h)).trans ?_
  have b:=maximal_nn
  have t:=M.ht
  rw [ENNReal.tsum_mul_left,scalarCharge,ENNReal.ofReal_mul (p:=maximalC*M.T*(M.peakPrice p)^2) (by positivity)]
  exact mul_le_mul' le_rfl (M.uniform_rows p)

end Model

end UV.OpticalMoment
