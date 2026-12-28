import UV.OpticalEndpointGapEdge

/-! Sum over every dyadic cell before integrating over the radial law. No independence of overlapping increments is needed. -/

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
theorem sum_grid {b:ℝ} (hb:0≤b) :
    (∑' n:ℕ,∑' _:Fin (2^n),ENNReal.ofReal (b*(1/4:ℝ)^n)) =
      ENNReal.ofReal (2*b) := by
  have g:=hasSum_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  have s:=g.mul_left b
  have v:(2:ℝ)*b=∑' n:ℕ,b*(1/2:ℝ)^n := by rw [s.tsum_eq];ring
  rw [v,ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) s.summable]
  apply tsum_congr
  intro n
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_left_comm,←mul_pow]
  norm_num

theorem envelope_estimate (ht:0<T) :
    ∃ C : ℝ,0≤C ∧ ∀ m:ℕ,6≤m →
     (∫⁻ p,envelope p ^(2*m) ∂neutralContinuousRadialLaw ht)
       ≤ ENNReal.ofReal (C*(T*exp 36)^m*(m.factorial:ℝ)) := by
  obtain ⟨C,h,b⟩:=edge_moments ht
  refine ⟨2*C,by positivity,fun m hm=>?_⟩
  let f (n:ℕ) (k:Fin (2^n)) (p:RadialHistory T):=(ENNReal.ofReal (edge n k.val p))^(2*m)
  have z (n:ℕ) (k:Fin (2^n)) : Measurable (f n k) :=
    (edge_m n k.val).ennreal_ofReal.pow_const _
  refine (lintegral_mono (μ:=neutralContinuousRadialLaw ht) (envelope_sum m)).trans ?_
  rw [lintegral_tsum (f:=fun n p=>∑' k,f n k p)
    (fun n=>(Measurable.ennreal_tsum (z n)).aemeasurable),
    show 2*C*(T*exp 36)^m*(m.factorial:ℝ)=2*(C*(T*exp 36)^m*(m.factorial:ℝ)) by ring,
    ←sum_grid (by positivity)]
  refine ENNReal.tsum_le_tsum fun n=>?_
  rw [lintegral_tsum (fun k=>(z n k).aemeasurable)]
  exact ENNReal.tsum_le_tsum (fun k=>b m hm n k.val k.isLt)

def rough (p:RadialHistory T):= (envelope p).toReal
theorem rough_m : Measurable (rough (T:=T)) := envelope_m.ennreal_toReal
theorem rough_nn (p:RadialHistory T) : 0≤rough p := ENNReal.toReal_nonneg

theorem finite_ae (ht:0<T) :
    ∀ᵐ p ∂neutralContinuousRadialLaw ht,envelope p≠⊤ := by
  obtain ⟨_,_,b⟩:=envelope_estimate ht
  filter_upwards [ae_lt_top (envelope_m.pow_const _) ((b 6 le_rfl).trans_lt
    ENNReal.ofReal_lt_top).ne] with p hp
  exact fun h=>hp.ne (ENNReal.pow_eq_top_iff.mpr ⟨h,by decide⟩)

theorem rough_controls {p:RadialHistory T} (hp:envelope p≠⊤) {n k:ℕ} (hk:k<2^n) :
    |p.val (grid T n (k+1))-p.val (grid T n k)| ≤ rough p*shrink^n := by
  apply (div_le_iff₀ (pow_pos shrink_pos _)).mp
  change edge n k p ≤ (envelope p).toReal
  rw [←ENNReal.ofReal_le_iff_le_toReal hp]
  exact le_iSup_of_le n (le_iSup_of_le (⟨k,hk⟩:Fin (2^n)) le_rfl)

end Gap

end UV.OpticalMoment
