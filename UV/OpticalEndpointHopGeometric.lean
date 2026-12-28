import UV.OpticalEndpointHopDurations

/-! The first hop costs T times the absolute coupling. Each additional hop costs at most twice the absolute coupling divided by the mass. This leaves the two terminal time variables available for Fourier transformation. -/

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

def smallRatio := 2*|M.g|/M.m

theorem ratio_nonneg : 0≤M.smallRatio :=
  div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) M.hm.le

theorem duration_one : M.durationMass 1=ENNReal.ofReal (M.T*|M.g|) := by
  rw [duration_step]
  simp [costTimes,firstHop,bareDecay,visitTimes,tuples,Measure.pi_empty_univ,
    volume_Ioc,ENNReal.ofReal_mul M.ht.le,mul_comm]

theorem duration_next (n:ℕ) : M.durationMass (n+2)≤
    ENNReal.ofReal M.smallRatio*M.durationMass (n+1) := by
  rw [M.duration_step (n+1),durationMass,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  have m : Measurable (fun t:ℝ=>ENNReal.ofReal (M.bareDecay t (x 0))) :=
    (measurable_const.mul (measurable_id.sub measurable_const).abs).exp.ennreal_ofReal
  simp_rw [firstHop,ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (M.bareDecay_range _ _).1.le),
    ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_mul_const _ (measurable_const.mul m),lintegral_const_mul _ m]
  refine mul_le_mul' ((mul_le_mul' le_rfl (M.bareDecay_int _)).trans_eq ?_) le_rfl
  rw [←ENNReal.ofReal_mul (abs_nonneg _),smallRatio]
  congr 1
  ring

theorem geometric (n:ℕ) : M.durationMass (n+1)≤
    ENNReal.ofReal (M.T*|M.g| * M.smallRatio^n) := by
  induction n with
  | zero=>simp [duration_one]
  | succ n ih=>
    refine (M.duration_next n).trans ((mul_le_mul' le_rfl ih).trans_eq ?_)
    rw [←ENNReal.ofReal_mul M.ratio_nonneg,pow_succ]
    congr 1
    ring

theorem times_summable (h:2*|M.g|<M.m) : (∑' n,M.durationMass n)<⊤ := by
  have b : M.smallRatio<1 := (div_lt_one M.hm).mpr h
  have a := (summable_geometric_of_lt_one M.ratio_nonneg b).mul_left (M.T*|M.g|)
  rw [tsum_eq_zero_add' ENNReal.summable,duration_zero]
  refine ENNReal.add_lt_top.mpr ⟨by simp,lt_of_le_of_lt (ENNReal.tsum_le_tsum M.geometric) ?_⟩
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>mul_nonneg (mul_nonneg M.ht.le (abs_nonneg _))
    (pow_nonneg M.ratio_nonneg i)) a]
  exact ENNReal.ofReal_lt_top

end Model

end UV.OpticalMoment
