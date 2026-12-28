import UV.OpticalEndpointHopForward
import UV.SelectionFinishMarginal

/-! A bounded terminal test on the exact radial grid. Reflection puts the charged eigenfunction on the incoming end and needs no continuity of the terminal test. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open RadialCut
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}

open private UV.OpticalPairVolume.terminal_pair from UV.SelectionFinishGrid
open private UV.OpticalPairVolume.readout UV.OpticalPairVolume.meas_readout from UV.NeutralFinishGrid
open private UV.SeamAngular.paired_radial_test from UV.SelectionFinishMarginal
namespace Profile
variable (f:Profile a) {H:ℝ→ℝ} (m:Measurable H) {D:ℝ} (b:∀ r,H r∈Icc 0 D)

def blockTest (H:ℝ→ℝ) (n:ℕ) (p:RadialHistory T) :=
  H (p.val T)*exp (-amount j n p)*f.f (p.val 0)

include m in
theorem block_m (n:ℕ) : Measurable (f.blockTest (T:=T) H n) :=
  ((m.comp (observe T)).mul (amount_m j n).neg.exp).mul (f.m.comp (observe 0))

include ht b in
theorem block_bound (n:ℕ) (p:RadialHistory T) : f.blockTest H n p∈Icc 0 (D*f.C) := by
  have x := (b (p.val T)).1
  have y := (f.cap (p.val 0)).1
  exact ⟨mul_nonneg (mul_nonneg x (exp_nonneg _)) y,
    mul_le_mul ((mul_le_of_le_one_right x (exp_le_one_iff.mpr (neg_nonpos.mpr
      (amount_nn ht j n p)))).trans (b _).2) (f.cap _).2 y (x.trans (b _).2)⟩

def stepOperator (j:Gap.Sector) (T:ℝ) (n:ℕ) := neutralFriedrichsHeat (tick T n)*
  selectionMultiplier (centrifugal j) (centrifugal_m j) (centrifugal_nn j) (tick T n)

include m b in
theorem block_heat (v:RadialL2)
    (hv:∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r) (n:ℕ) :
    (↑(∫ p,f.blockTest H n p ∂neutralContinuousRadialLaw ht):ℂ)=
      (exp (T*energy):ℂ)*⟪v,(stepOperator j T n ^ (2^n:ℕ)) a.v⟫ := by
  let w (t r:ℝ):=-t*centrifugal j r
  have mw (t):Measurable (w t) := measurable_const.mul (centrifugal_m j)
  have hh:=tick_pos ht n
  have q := UV.OpticalPairVolume.terminal_pair w mw H m b hh
    (fun r=>(mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le)
      (centrifugal_nn j r)).trans zero_le_one)
    _ (selection_multiplier_coe _ (centrifugal_m j) (centrifugal_nn j) hh)
    v hv (2^n) f.representation f.m (fun r=>(f.cap r).1) (fun r=>(f.cap r).2)
  have mr:=UV.OpticalPairVolume.meas_readout w mw H m (tick T n) (2^n) f.m
  have e : ((2^n:ℕ):ℝ)*tick T n=T := by unfold tick;push_cast;field_simp
  rw [←forward_law ht n,lintegral_map mr (forward_m T n),e] at q
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p=>(f.block_bound ht b n p).1)
    (f.block_m m n).aestronglyMeasurable]
  refine Eq.trans ?_ q
  congr 2
  apply lintegral_congr
  intro p
  have z : forward T n p (2^n)=p.val T := by
    unfold forward
    rw [min_self,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)]
  have t : forward T n p 0=p.val 0 := by simp [forward]
  simp only [UV.OpticalPairVolume.readout,blockTest,amount,z,t,w,neg_mul,Finset.sum_neg_distrib]

include m b in
theorem pairing_test :
    ∃ v:RadialL2,(∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r) ∧
      ⟪v,a.v⟫=(↑(∫ r,H r*f.f r ∂law):ℂ) := by
  obtain ⟨v,hv⟩:=UV.SeamAngular.paired_radial_test m b
  refine ⟨v,hv,?_⟩
  rw [f.marginal,L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hv,neutral_prepared_mode_coe,a.rep] with r h e k
  rw [RCLike.inner_apply,h,e,k,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  unfold unitWave
  push_cast
  ring

end Profile

end Hopping

end UV.OpticalMoment
