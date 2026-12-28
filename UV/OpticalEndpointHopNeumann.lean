import UV.OpticalEndpointHopRow

/-! A uniform remainder at the two-band inverse, prior to the electric expansion. The one exceptional contact value is separated explicitly at order zero. -/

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
open Flow
variable {V:ℝ→ℂ}


def totalJet (V:ℝ→ℂ) (j:Bool) (s:ℝ) (n:ℕ) (i:Bool) (t:ℝ) :=
  ∑ k∈Finset.range n,M.jet V j s k i t

theorem exact_m (v:Continuous V) (j:Bool) (s:ℝ) (i:Bool) :
    Measurable (M.exactColumn V j s i) :=
  Flow.green_m M.m M.T (V:=fun _=>V) (v.measurable.comp measurable_snd) (fun _=>v)
    measurable_const measurable_id i j

theorem jet_residual (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (j:Bool) {s:ℝ}
    (hs:s∈Icc 0 M.T) (n:ℕ) (i:Bool) {t:ℝ} (ht:t∈Icc 0 M.T)
    (h:M.direct j s i t=if i=j then M.bareSlot i t s else 0) :
    M.totalJet V j s (n+1) i t-M.exactColumn V j s i t=
      ∫ r,M.rowKernel V i t r*(M.totalJet V j s n (!i) r-M.exactColumn V j s (!i) r) ∂M.slab := by
  have a (k:ℕ) : Integrable (fun r=>M.rowKernel V i t r*M.jet V j s k (!i) r) M.slab:=
    M.rowIntegral v b i t (M.jet_m v j s k (!i)) _ (fun r _=>M.jet_bound v b j s k (!i) r)
  have c:Integrable (fun r=>M.rowKernel V i t r*M.exactColumn V j s (!i) r) M.slab :=
    M.rowIntegral v b i t (M.exact_m v j s (!i)) (expense M.m V M.T)
      (fun _ hr=>point_bound M.hm v hs hr (!i) j)
  simp only [totalJet,mul_sub,Finset.mul_sum]
  rw [integral_sub (integrable_finset_sum _ (fun k _=>a k)) c,
    integral_finset_sum _ (fun k _=>a k),Finset.sum_range_succ',M.jet_zero,
    M.resolvent v j hs i ht,h,add_comm (if i=j then _ else _),add_sub_add_right_eq_sub]
  simp_rw [M.jet_succ v b]
  rfl

theorem neumann_remainder (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (j:Bool)
    {s:ℝ} (hs:s∈Icc 0 M.T) (n:ℕ) (i:Bool) {t:ℝ} (ht:t∈Icc 0 M.T)
    (h:M.direct j s i t=if i=j then M.bareSlot i t s else 0) :
    ‖M.totalJet V j s n i t-M.exactColumn V j s i t‖≤expense M.m V M.T*M.smallRatio^n := by
  induction n generalizing i t with
  | zero=>
    simp only [totalJet,Finset.range_zero,Finset.sum_empty,zero_sub,norm_neg,pow_zero,mul_one]
    exact point_bound M.hm v hs ht i j
  | succ n ih=>
    rw [M.jet_residual v b j hs n i ht h,pow_succ,←mul_assoc]
    apply M.row_norm b i t _
      (mul_nonneg (expense_pos M.hm V M.ht.le).le (pow_nonneg M.ratio_nonneg n))
    filter_upwards [M.direct_ae j s,ae_restrict_mem measurableSet_Ioc] with r hr a
    exact ih _ (Ioc_subset_Icc_self a) (hr _)

theorem neumann_exact (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    (j:Bool) {s:ℝ} (hs:s∈Icc 0 M.T) (i:Bool) {t:ℝ} (ht:t∈Icc 0 M.T)
    (h:t≠s ∨ i≠j ∨ i=true) :
    HasSum (fun n=>M.jet V j s n i t) (M.exactColumn V j s i t) := by
  have a:Summable (fun n=>M.jet V j s n i t) :=
    (ENNReal.summable_toReal (M.times_summable small).ne).of_norm_bounded
      (fun n=>M.jet_bound v b j s n i t)
  have d:M.direct j s i t=if i=j then M.bareSlot i t s else 0 := by
    rcases h with h|h|h
    · simp [direct,Ne.symm h]
    · simp [direct,h]
    · simp [direct,h]
  rw [a.hasSum_iff_tendsto_nat,tendsto_iff_norm_sub_tendsto_zero]
  have w : M.smallRatio<1:=(div_lt_one M.hm).mpr small
  have q:=(tendsto_pow_atTop_nhds_zero_of_lt_one M.ratio_nonneg w).const_mul (expense M.m V M.T)
  rw [mul_zero] at q
  exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>M.neumann_remainder v b j hs n i ht d) q

end Model

end UV.OpticalMoment
