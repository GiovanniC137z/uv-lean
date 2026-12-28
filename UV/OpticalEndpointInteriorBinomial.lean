import UV.OpticalEndpointInteriorReflection

/-! An elementary binomial tail estimate for vanishing moments of the actual heat operator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

theorem centered_power {X : Operator} (hX : ‖recenter X‖≤1) (k : ℕ) :
    ‖recenter X^k‖≤1 := by
  induction k with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    exact (norm_mul_le ..).trans (mul_le_one₀ ih (norm_nonneg _) hX)

theorem centered_term {X : Operator} {u v : RadialL2} {m : ℕ}
    (hX : ‖recenter X‖≤1)
    (h : ∀ i : ℕ, i≤m → ⟪u,(X^i) v⟫=0) (N k : ℕ) :
    (2:ℝ)^m * ‖⟪u,(recenter X^k * (1:Operator)^(N-k) * (N.choose k:Operator)) v⟫‖ ≤
      2^k * (1:ℝ)^(N-k) * (N.choose k:ℝ) * (‖u‖*‖v‖) := by
  rw [one_pow,mul_one,one_pow,mul_one,← nsmul_eq_mul',← Nat.cast_smul_eq_nsmul ℝ,
    ContinuousLinearMap.smul_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right]
  by_cases hk : k≤m
  · have t := centered_moments h k 0 (by omega)
    rw [pow_zero,one_mul] at t
    rw [t,mul_zero,norm_zero,mul_zero]
    positivity
  rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (Nat.cast_nonneg _)]
  have e : ‖⟪u,(recenter X^k) v⟫‖ ≤ ‖u‖*‖v‖ :=
    (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      (((recenter X^k).le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg v) (centered_power hX k))) (norm_nonneg _))
  rw [mul_assoc (2^k)]
  gcongr
  · norm_num
  · omega

theorem binomial_decay {X : Operator} {u v : RadialL2} {n : ℕ}
    (hX : ‖recenter X‖≤1)
    (h : ∀ i : ℕ, i≤3*n → ⟪u,(X^i) v⟫=0) :
    ‖⟪u,(X^(4*n)) v⟫‖ ≤ (81/128:ℝ)^n * (‖u‖*‖v‖) := by
  have d : (2:ℝ)^(3*n)*‖⟪u,((recenter X+1)^(4*n)) v⟫‖ ≤
      ((2:ℝ)+1)^(4*n)*(‖u‖*‖v‖) := by
    rw [(Commute.one_right _).add_pow,ContinuousLinearMap.sum_apply,inner_sum,add_pow,
      Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => centered_term hX h (4*n) k
  rw [recenter,sub_add_cancel,smul_pow,ContinuousLinearMap.smul_apply,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,norm_mul,RCLike.norm_ofReal,
    abs_of_nonneg (by positivity),←mul_assoc,pow_mul (2:ℝ) 3,pow_mul (2:ℝ) 4,
    pow_mul (2+1:ℝ) 4,←mul_pow] at d
  norm_num at d
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact d

end InteriorHeat

end UV.OpticalMoment
