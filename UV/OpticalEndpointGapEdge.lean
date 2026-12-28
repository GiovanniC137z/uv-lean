import UV.OpticalEndpointGapSharp

/-! Uniform moments of the rescaled increments, summed at one scale. The loss of one power from counting cells is explicit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

variable {T:ℝ}
theorem edge_power (ht:0<T) (n k m:ℕ) (p:RadialHistory T) :
    edge n k p ^(2*m) = (T^m*(shrink^m)^n)*
       radialRatio (grid T n k) (grid T n (k+1)) p ^m := by
  rw [pow_mul,edge_sq ht,mul_pow,mul_pow,pow_right_comm shrink n m]

theorem edge_moments (ht:0<T) :
    ∃ C : ℝ,0≤C ∧ ∀ m:ℕ,6≤m → ∀ n k:ℕ,k<2^n →
      (∫⁻ p,(ENNReal.ofReal (edge n k p))^(2*m) ∂neutralContinuousRadialLaw ht)
        ≤ ENNReal.ofReal (C*(T*exp 36)^m*(m.factorial:ℝ)*(1/4:ℝ)^n) := by
  obtain ⟨C,c,h⟩:=gaussian_ratio ht
  refine ⟨C,c,fun m hm n k hk=>?_⟩
  have a:=grid_mem ht (Nat.le_of_lt hk)
  have b:=grid_mem ht (Nat.succ_le_of_lt hk)
  have u:=h m (by omega) _ a _ b (sub_pos.mp (by rw [grid_length];exact step_pos ht n))
  obtain ⟨_,_,v⟩:=neutral_increment_moments ht m
  have i:=(v _ a _ b).1
  let A := T^m*(shrink^m)^n
  have z:=shrink_pos
  have hn : 0≤A := by unfold A;positivity
  have f (p:RadialHistory T) :
      (ENNReal.ofReal (edge n k p))^(2*m) = ENNReal.ofReal (A*
          radialRatio (grid T n k) (grid T n (k+1)) p^m) := by
    rw [←ENNReal.ofReal_pow (edge_nn ..),edge_power ht]
  simp_rw [f]
  rw [←ofReal_integral_eq_lintegral_ofReal (i.const_mul A)
    (ae_of_all _ fun _=>mul_nonneg hn (pow_nonneg (radial_ratio_nonneg ..) _)),integral_const_mul]
  have e : shrink^m≤1/4 := by
    apply (pow_le_pow_of_le_one z.le shrink_lt.le hm).trans
    rw [show 6=3*2 by decide,pow_mul,shrink_cube];norm_num
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left u hn).trans
  unfold A
  rw [show T^m*(shrink^m)^n*(C*exp 36^m*(m.factorial:ℝ))=
        C*(T*exp 36)^m*(m.factorial:ℝ)*(shrink^m)^n by rw [mul_pow];ring]
  gcongr

def envelope (p:RadialHistory T) : ℝ≥0∞ :=
  ⨆ n:ℕ,⨆ k:Fin (2^n),ENNReal.ofReal (edge n k.val p)

theorem envelope_m : Measurable (envelope (T:=T)) :=
  Measurable.iSup fun n=>Measurable.iSup fun k=>(edge_m n k.val).ennreal_ofReal

theorem envelope_sum (m:ℕ) (p:RadialHistory T) :
    envelope p ^(2*m) ≤
      ∑' n:ℕ,∑' k:Fin (2^n),(ENNReal.ofReal (edge n k.val p))^(2*m) := by
  rw [envelope,ENNReal.iSup_pow]
  refine iSup_le fun n=>le_trans ?_ (ENNReal.le_tsum n)
  letI : Nonempty (Fin (2^n)):=⟨⟨0,by positivity⟩⟩
  rw [ENNReal.iSup_pow]
  exact iSup_le fun k=>ENNReal.le_tsum k

end Gap

end UV.OpticalMoment
