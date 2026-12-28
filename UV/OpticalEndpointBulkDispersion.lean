import UV.OpticalEndpointBulkModes
import UV.OpticalEndpointTips

/-! On the nonzero reciprocal lattice, the extra mode changes the covariance from D⁻¹ to (D+η²)⁻¹. The common harmonic convention holds even at the zero carrier. -/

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
variable {cal : Bool} (M : Model cal)
def freeDen (z : Photon) := z.2^2+‖M.momentum z.1‖^2
def bulkLine (z : Beam) :=
  if z.1.1=0 then 0 else (M.freeDen z.1+z.2^2)⁻¹

def attenuate (z : Beam) := sqrt (M.freeDen z.1/(M.freeDen z.1+z.2^2))

theorem attenuate_m : Measurable M.attenuate := by
  have h : Measurable M.freeDen :=
    (measurable_snd.pow_const (2:ℕ)).add ((M.waveNumber measurable_id).pow_const (2:ℕ))
  exact continuous_sqrt.measurable.comp ((h.comp measurable_fst).div
    ((h.comp measurable_fst).add (measurable_snd.pow_const (2:ℕ))))

theorem attenuate_band (z : Beam) :
    0≤M.attenuate z ∧ M.attenuate z≤1 ∧ M.attenuate z^2*M.lineT z.1=M.bulkLine z := by
  have h : 0≤M.freeDen z.1 := by unfold freeDen; positivity
  have s := add_nonneg h (sq_nonneg z.2)
  refine ⟨sqrt_nonneg _,?_,?_⟩
  · apply sqrt_le_one.mpr
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) s
  · by_cases hk : z.1.1=0
    · simp [lineT,bulkLine,hk]
    have q : 0<M.freeDen z.1 := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (M.freq_pos hk))
    rw [bulkLine,if_neg hk,lineT,if_neg hk,attenuate,sq_sqrt (div_nonneg h s)]
    change M.freeDen z.1/(M.freeDen z.1+z.2^2)*(M.freeDen z.1)⁻¹=_
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ q.ne',one_mul]

end Model

end UV.OpticalMoment
