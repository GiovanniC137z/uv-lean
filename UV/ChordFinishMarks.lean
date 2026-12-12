import UV.ChordFinishRapid
import UV.ChordFinishDisplays

/-! Endpoint differentiation and all labelled real Schur contacts. -/
noncomputable section

namespace UV.HeatLinkMarks
open Set Filter MeasureTheory Real UV.SectorPlane
open scoped RealInnerProductSpace ContDiff

theorem endpoint_gradient {A : OSFourSpace → OSFourSpace} (ha : ContDiff ℝ 1 A)
    (x z : OSFourSpace) (u : UnitVector OSFourSpace) :
    HasDerivAt (fun a : ℝ => ∫ t in (0:ℝ)..1, ⟪z+a • u.val,A (x+t • (z+a • u.val))⟫)
      (∫ t in (0:ℝ)..1, (⟪u.val,A (x+t • z)⟫ + t*⟪z,fderiv ℝ A (x+t • z) u.val⟫)) 0 := by
  let w := fun a : ℝ => z+a • u.val
  let F := fun (a t : ℝ) => ⟪w a,A (x+t • w a)⟫
  let G := fun (a t : ℝ) => ⟪u.val,A (x+t • w a)⟫ + t*⟪w a,fderiv ℝ A (x+t • w a) u.val⟫
  have d (a t : ℝ) : HasDerivAt (fun b => F b t) (G a t) a := by
    have dw : HasDerivAt w u.val a := UV.RelativeSoft.Chord.velocity z u.val a
    have dt := (ha.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt a
      ((dw.const_smul t).const_add x)
    have d1 := dw.inner ℝ dt
    rw [add_comm] at d1
    simpa only [Function.comp_def,map_smul,real_inner_smul_right] using d1
  have cf a : Continuous (F a) := by unfold F; have := ha.continuous; fun_prop
  have cg : Continuous (Function.uncurry G) := by
    have := ha.continuous
    have h := ha.continuous_fderiv le_rfl
    unfold Function.uncurry G w
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn cg.continuousOn
  have bd : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0:ℝ) 1 → ∀ a ∈ Metric.ball (0:ℝ) 1, ‖G a t‖ ≤ C := by
    refine Eventually.of_forall fun t ht a ha => hC (a,t) ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] at ha
    exact ⟨⟨ha.1.le,ha.2.le⟩,ht.1.le,ht.2⟩
  have g0 : Continuous (G 0) := cg.comp (continuous_const.prodMk continuous_id)
  have H := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun _ => C) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun a => (cf a).aestronglyMeasurable)
    ((cf 0).intervalIntegrable ..) g0.aestronglyMeasurable bd
    (continuous_const.intervalIntegrable ..) (Eventually.of_forall fun t _ a _ => d a t)).2
  simpa [G,w,F] using H

end UV.HeatLinkMarks

namespace UV.HeatLinkDeterminant
open ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} [DecidableEq ι]
local notation "O" => (H →L[ℂ] H)

private def realAdj : O →L[ℝ] O where
  toFun := fun T => T.adjoint
  map_add' := by intros; simp
  map_smul' := by
    intro c T
    simp [←Complex.coe_smul]
    rw [map_smulₛₗ]; simp
  cont := adjoint.continuous

def schurContact (m : ℝ) (W : Finset ι → O) (J : Finset ι) : O :=
  (if J=∅ then m • ContinuousLinearMap.id ℂ H else 0) +
  m⁻¹ • ∑ S ∈ J.powerset, (W S).adjoint.comp (W (J \ S))

theorem schur_contact_zero (m : ℝ) (W : Finset ι → O) :
    schurContact m W ∅ = m • ContinuousLinearMap.id ℂ H + m⁻¹ • (W ∅).adjoint.comp (W ∅) := by
  simp [schurContact]

set_option maxHeartbeats 800000 in
theorem schur_contact_step (m : ℝ) (W : ℝ → Finset ι → O)
    {J : Finset ι} {i : ι} (hi : i ∉ J) (a : ℝ)
    (h : ∀ S ⊆ J, HasDerivAt (fun t => W t S) (W a (insert i S)) a) :
    HasDerivAt (fun t => schurContact m (W t) J) (schurContact m (W a) (insert i J)) a := by
  let B := (compL ℂ H H H).bilinearRestrictScalars ℝ
  have hd : HasDerivAt (fun t => ∑ S ∈ J.powerset, (W t S).adjoint.comp (W t (J \ S)))
      (∑ S ∈ J.powerset, ((W a (insert i S)).adjoint.comp (W a (J \ S))+
        (W a S).adjoint.comp (W a (insert i (J \ S))))) a := by
    refine HasDerivAt.fun_sum ?_
    intro S hS
    have da : HasDerivAt (fun t => (W t S).adjoint) (W a (insert i S)).adjoint a := (realAdj (H:=H)).hasFDerivAt.comp_hasDerivAt a
      (h S (Finset.mem_powerset.mp hS))
    have db := B.hasFDerivAt.comp_hasDerivAt a da
    exact db.clm_apply (h (J \ S) Finset.sdiff_subset)
  unfold schurContact
  rw [if_neg (Finset.insert_ne_empty i J),zero_add,Finset.sum_powerset_insert hi]
  convert (hd.const_smul (m⁻¹)).const_add (if J=∅ then m • ContinuousLinearMap.id ℂ H else 0) using 1
  rw [Finset.sum_add_distrib,add_comm]
  congr 2
  · refine Finset.sum_congr rfl fun S _ => ?_
    have he : insert i J \ insert i S = J \ S := by ext x; simp; grind
    rw [he]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have his : i∉S := fun h' => hi ((Finset.mem_powerset.mp hS) h')
    rw [Finset.insert_sdiff_of_notMem J his]

end UV.HeatLinkDeterminant
