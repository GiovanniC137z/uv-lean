import UV.OpticalEndpointOrderedBounded

/-! Both directions of the Schur estimate. The time dependence of the heat lapse is kept at the actual hop time in both integrals. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel

theorem duration_i (s:ℝ) : Integrable (fun t=>M.duration t s) M.slab :=
  Integrable.of_bound (by unfold duration bareDecay;fun_prop) 1 (ae_of_all _ fun t=>by
    rw [Real.norm_of_nonneg (M.timeSlots.bareDecay_range t s).1.le]
    exact (M.timeSlots.bareDecay_range ..).2)

theorem by_images {f:TwoBandPoint→ℝ} {s:ℝ} {x:Spatial} (u:ℝ→ℝ)
    (hf:Integrable f M.boxLaw) (nn:∀ y,0≤f y) (a:∀ t,0<u t)
    (b:∀ t y,f (t,y)≤M.duration t s * (|M.g| * M.images (u t) x y)) :
    (∫ y,f y ∂M.boxLaw)≤M.contraction := by
  rw [integral_prod _ hf]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _=>integral_nonneg (fun _=>nn _)))
    ((M.duration_i s).mul_const |M.g|) (ae_of_all _ fun t=>?_)).trans ?_
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun _=>nn _))
      (((M.image_i (a t) x).const_mul |M.g|).const_mul (M.duration t s))
      (ae_of_all _ (b t))).trans_eq
    rw [integral_const_mul,integral_const_mul,M.image_mass (a t),mul_one]
  · rw [integral_mul_const,contraction]
    exact (mul_le_mul_of_nonneg_right (M.duration_budget s) (abs_nonneg _)).trans_eq (by ring)

variable {p:M.Path} (A:Flux) (e:ℝ) (hp:M.inside p) (i:Bool)

theorem edge_row (x:TwoBandPoint) :
    (∫ y,‖(M.slabHop p A e hp i).val x y‖ ∂M.boxLaw)≤M.contraction := by
  let K:=M.slabHop p A e hp i
  have h:Integrable (fun y=>K.val x y) M.boxLaw:=Integrable.of_bound
    ((K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    K.bound (ae_of_all _ (K.bounded x))
  refine M.by_images (s:=x.1) (x:=x.2) (M.lapseAt p) h.norm (fun _=>norm_nonneg _)
    (M.lapseAt_pos p) (fun t y=>?_ )
  exact (M.edge_envelope p A e i x (t,y)).trans_eq
    (by simp only [duration,bareDecay];rw [abs_sub_comm])

theorem edge_col (y:TwoBandPoint) :
    (∫ x,‖(M.slabHop p A e hp i).val x y‖ ∂M.boxLaw)≤M.contraction := by
  let K:=M.slabHop p A e hp i
  have h:Integrable (fun x=>K.val x y) M.boxLaw:=Integrable.of_bound
    ((K.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    K.bound (ae_of_all _ (fun x=>K.bounded x y))
  refine M.by_images (s:=y.1) (x:=y.2) (fun _=>M.lapseAt p y.1) h.norm (fun _=>norm_nonneg _)
    (fun _=>M.lapseAt_pos p _) (fun t x=>?_ )
  exact (M.edge_envelope p A e i (t,x) y).trans_eq (by
    simp only [images]
    rw [twoBand_heat_envelope_symm])

theorem edge_op : ‖operator M.boxLaw (M.slabHop p A e hp i)‖≤M.contraction :=
  schur_test _ _ M.contraction_nn (M.edge_row A e hp i) (M.edge_col A e hp i)

end Model

end UV.OpticalMoment
