import UV.OpticalEndpointSpectrum
import UV.NeutralTipHeatKernel

/-! A positive heat contraction reflected across its spectral midpoint stays contractive. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

def recenter (X : Operator) : Operator := (2:ℝ) • X - 1

theorem centered_heat {h : ℝ} (hh : 0<h) : ‖recenter (neutralFriedrichsHeat h)‖ ≤ 1 := by
  let G := complexNeutralGreen
  let v := inverseHeat h
  have a : Continuous v := (UV.SeamResummed.heat_diff h).continuous
  have e : cfc (fun x => 2*v x-1) G=recenter (neutralFriedrichsHeat h) := by
    rw [cfc_sub (fun x => 2*v x) (fun _ => 1) G (continuous_const.mul a).continuousOn
      continuousOn_const,cfc_const_mul 2 v G a.continuousOn,cfc_const (1:ℝ) G
        complex_neutral_green_isPositive.isSelfAdjoint,map_one]
    rfl
  rw [←e]
  apply norm_cfc_le zero_le_one
  intro x hx
  have hp := spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx
  rcases hp.eq_or_lt with he|p
  · simp [←he,v,inverseHeat,expNegInvGlue.zero]
  change ‖2*inverseHeat h x-1‖ ≤ (1:ℝ)
  rw [inverseHeat_positive_energy p hh,Real.norm_eq_abs,abs_le]
  have e₁ := exp_pos (-h/x)
  have e₂ := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) p.le)
  constructor <;> linarith

theorem centered_moments {X : Operator} {u v : RadialL2} {m : ℕ}
    (h : ∀ i : ℕ, i≤m → ⟪u,(X^i) v⟫=0) (k l : ℕ) (hl : l+k≤m) :
    ⟪u,(X^l * recenter X^k) v⟫=0 := by
  induction k generalizing l with
  | zero => simpa using h l (by omega)
  | succ k ih =>
    have he : X^l * recenter X^(k+1) =
        (2:ℝ) • (X^(l+1)*recenter X^k) - (X^l*recenter X^k) := by
      rw [pow_succ' (recenter X),←mul_assoc,show recenter X=(2:ℝ) • X-1 from rfl,
        mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,←pow_succ]
    rw [he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
      RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,ih (l+1) (by omega),
      ih l (by omega),mul_zero,sub_zero]

end InteriorHeat

end UV.OpticalMoment
