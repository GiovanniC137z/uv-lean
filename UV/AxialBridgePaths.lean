import UV.AxialBridgePair

/-! The two pieces agree at their endpoints almost surely. The resulting path is continuous, closed and separated from zero. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


instance loops_finite (hh : 0<h) : IsFiniteMeasure (loops hh) := by unfold loops;infer_instance

theorem sewn (hh : 0<h) : ∀ᵐ p ∂loops hh,ends p.1=ends p.2 := by
  have he : ∀ᵐ p ∂(half hh).map ends ⊗ₘ segment hh, ends p.2=p.1 := by
    rw [segment,compProd_map_condDistrib measurable_id.aemeasurable]
    apply (ae_map_iff (p:=fun p : (ℝ×ℝ)×RadialHistory h => ends p.2=p.1)
      ((ends_m h).prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun ((ends_m h).comp measurable_snd) measurable_fst)).mpr
    exact .of_forall fun _ => rfl
  apply Measure.ae_comp_of_ae_ae (measurableSet_eq_fun
    ((ends_m h).comp measurable_fst) ((ends_m h).comp measurable_snd))
  filter_upwards [Measure.ae_ae_of_ae_compProd he] with x hx
  rw [Kernel.prod_apply]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hx] with p hl hr
  exact hl.trans hr.symm

def path (p : Duo h) (s : ℝ) := if s≤h then p.1.val s else p.2.val (h+h-s)

theorem path_m (h : ℝ) : Measurable (Function.uncurry (path (h:=h))) := by
  unfold Function.uncurry path
  apply Measurable.ite (measurableSet_le measurable_snd measurable_const)
  · exact (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_snd)).measurable
  exact (continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst.snd).prodMk (continuous_const.sub continuous_snd))).measurable

theorem loop_support (hh : 0<h) :
    ∀ᵐ p ∂loops hh,Continuous (path p) ∧ path p 0=path p (h+h) ∧
      ∀ s ∈ Icc (0:ℝ) (h+h),path p s ∈ Ioc (0:ℝ) 1 := by
  have hw : ∀ᵐ p ∂half hh,∀ s∈Icc 0 h,p.val s≤1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (neutral_continuous_radial_wall hh)
  have wh : MeasurableSet {p : RadialHistory h | ∀ s ∈ Icc 0 h,p.val s≤1} := by
    rw [show {p : RadialHistory h | ∀ s ∈ Icc 0 h,p.val s≤1}=
        ⋂ s ∈ Icc 0 h,{p : RadialHistory h | p.val s≤1} from Set.ext fun _ => by simp]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
      ((continuous_eval_const _).comp continuous_subtype_val) continuous_const).measurableSet
  have hl := (ae_map_iff measurable_fst.aemeasurable wh).mp (by rwa [left_half hh] :
    ∀ᵐ p ∂(loops hh).map Prod.fst,∀ s∈Icc 0 h,p.val s≤1)
  have hr := (ae_map_iff measurable_snd.aemeasurable wh).mp (by rwa [right_half hh] :
    ∀ᵐ p ∂(loops hh).map Prod.snd,∀ s∈Icc 0 h,p.val s≤1)
  filter_upwards [sewn hh,hl,hr] with p hp h₁ h₂
  refine ⟨?_,?_,?_⟩
  · exact Continuous.if_le p.1.val.continuous (p.2.val.continuous.comp (continuous_const.sub continuous_id'))
      continuous_id' continuous_const fun s e => by
        rw [e,add_sub_cancel_right]
        exact congrArg Prod.snd hp
  · rw [path,if_pos hh.le,path,if_neg (show ¬h+h≤h by linarith),sub_self]
    exact congrArg Prod.fst hp
  intro s hs
  rw [path]
  split
  next he => exact ⟨p.1.property s ⟨hs.1,he⟩,h₁ _ ⟨hs.1,he⟩⟩
  next he =>
    have ht : h+h-s∈Icc (0:ℝ) h := ⟨sub_nonneg.mpr hs.2,by linarith⟩
    exact ⟨p.2.property _ ht,h₂ _ ht⟩

end UV.AxialBridge
