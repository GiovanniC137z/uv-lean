import UV.PhotonLimitTwoSources

/-! The projected weight is invariant under the joint reversal of all scalar and transverse quadratures. The product bound therefore has an exact square root. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open scoped Classical
variable {R a m σ g C:ℝ} (hr:0<R) (ha:0<a) (hs:0<σ) (hg:2*|g|<m)
  (hR:1≤R) (L q:ℝ)

def capped (t:ℝ) (k:ℕ) (x:ℝ):=min (k:ℝ) (exp (t*x))
theorem capped_nn (t:ℝ) (k:ℕ) (x:ℝ):0≤capped t k x:=le_min (by positivity) (exp_pos _).le
theorem capped_cont (t:ℝ) (k:ℕ):Continuous (capped t k):=by unfold capped;fun_prop
theorem capped_le (t:ℝ) (k:ℕ) (x:ℝ):‖capped t k x‖≤(k:ℝ):=by
  rw [Real.norm_of_nonneg (capped_nn ..)]
  exact min_le_left ..

include ha hs hg hR
theorem projected_exp (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1)
    (u:Sample) (n:ℕ):
    ∀ t k,(∫ x,capped t k (panelSource u n x)*weightProj hr m σ g a L q n x ∂white Key)≤
      priceTilt t (52192*C*q^2) (SlabPhoton.cost (trunc n) u)*(∫ x,weightProj hr m σ g a L q n x ∂white Key):=by
  have h:=finite_sources (cut_law (panels n)) (projected_cont hr hs hg hR L q a)
    ⟨_,fun x=>(le_abs_self _).trans (projected_bound hr hs hg hR L q x a)⟩
    e (fun x y=>curvature hr ha hs hg hR L q x y hb) (smaller (panels n) (trunc n) u)
  have b:trunc n⊆window (panels n):=Finset.Subset.refl _
  simp_rw [retain_power b u,retain_read b u] at h

  intro t k
  let W:=weightProj hr m σ g a L q n
  let y:=SlabPhoton.cylinder (trunc n) u
  have w:∀ x,0≤W x:=fun _=>(exp_pos _).le
  obtain ⟨i,l⟩:=h t
  have r (x:Sample):turnOn W y t (-x)=turnOn W y (-t) x:=by
    simp only [turnOn,y,W,SlabPhoton.cylinder,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
      reverse_weight hr L q,neg_mul]
  have a:(∫ x,turnOn W y t x ∂white Key)=(∫ x,turnOn W y (-t) x ∂white Key):=by
    have z:=integral_map (μ:=white Key) (reverse_white Key).measurable.aemeasurable
      (show AEStronglyMeasurable (turnOn W y t) ((white Key).map (fun x=>-x)) by
        rw [(reverse_white Key).map_eq];exact i.1)
    rw [(reverse_white Key).map_eq] at z
    simp_rw [r] at z
    exact z
  change Integrable (turnOn W y t) (white Key) at i
  change (∫ x,turnOn W y t x ∂white Key)* (∫ x,turnOn W y (-t) x ∂white Key)≤_ at l
  rw [←a,←sq] at l
  refine le_trans ?_ (le_of_sq_le_sq l (mul_nonneg (exp_pos _).le (integral_nonneg w)))
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _=>mul_nonneg (capped_nn ..) (w _)
  · exact i
  filter_upwards [panel_ae u n] with x j
  rw [j]
  exact mul_le_mul_of_nonneg_right (min_le_right ..) (w _)


end UV.PhotonLimit
