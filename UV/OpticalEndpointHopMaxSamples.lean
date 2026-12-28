import UV.OpticalEndpointHopMaxStencil

/-! The difference is evaluated at all 32ⁿ times and integrated over the entire frequency line. Parseval is applied before estimating the sum, which avoids an assumption of uniform pointwise inverse-frequency decay. -/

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
namespace Window
open Gap

variable {T:ℝ} (ht:0<T) (d:Data T)

theorem diff_c (n:ℕ) : Continuous (diff d.f (delta T n)) :=
  d.c.sub (d.c.comp (continuous_id.add continuous_const))

theorem diff_b (n:ℕ) (x:ℝ) : ‖diff d.f (delta T n) x‖≤d.B+d.B :=
  (norm_sub_le _ _).trans (add_le_add (d.b _) (d.b _))

theorem fluctuation_m (n i:ℕ) : Measurable (fluctuation d n i) :=
  (amplitude_measurable _ _ _ (diff_c d n).measurable).norm.pow_const (2:ℕ)

include ht in
theorem single_sample (n:ℕ) (i:ℕ) (hi:i∈Finset.range (2^(5*n))) :
    (∫⁻ ν,ENNReal.ofReal (fluctuation d n i ν)) ≤
      ENNReal.ofReal (2*π*(T*(d.B^2*(1/64:ℝ)^n))) := by
  let s:=grid T (5*n) i
  have h:=grid_mem ht (Finset.mem_range.mp hi).le
  obtain ⟨u,e⟩:=directed_interval_parseval 0 s _ (diff_c d n).measurable _ (diff_b d n)
  unfold fluctuation
  rw [←ofReal_integral_eq_lintegral_ofReal u (ae_of_all _ fun _=>sq_nonneg _),e,uIoc_of_le h.1]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let Q:=d.B^2*(1/64:ℝ)^n
  have q:0≤Q:=by unfold Q;positivity
  have f : IntegrableOn (fun t=>‖diff d.f (delta T n) t‖^2) (Ioc 0 s) :=
    ((diff_c d n).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (integral_mono_ae f (integrable_const Q) ?_).trans ?_
  swap
  · rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left h.1,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.2 q
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  exact d.modSq n t ⟨ht'.1.le,ht'.2.trans h.2⟩

def batch (n:ℕ) (ν:ℝ) := ∑ i∈Finset.range (2^(5*n)),ENNReal.ofReal (fluctuation d n i ν)

theorem batch_m (n:ℕ) : Measurable (batch d n) :=
  Finset.measurable_fun_sum _ fun i _=>(fluctuation_m d n i).ennreal_ofReal

include ht in
theorem batch_price (n:ℕ) :
    (∫⁻ ν,batch d n ν) ≤ ENNReal.ofReal ((2*π)*T*d.B^2*(1/2:ℝ)^n) := by
  unfold batch
  rw [lintegral_finset_sum _ (fun i _=>(fluctuation_m d n i).ennreal_ofReal)]
  refine (Finset.sum_le_sum (single_sample ht d n)).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  congr 1
  rw [show (2:ℝ)^5=32 by norm_num,
    show (1/2:ℝ)^n=32^n*(1/64:ℝ)^n by rw [←mul_pow];norm_num]
  ring

end Window

end Hopping

end UV.OpticalMoment
