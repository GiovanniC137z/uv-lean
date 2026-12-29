import UV.OpticalEndpointArbitraryJoint

/-! There is no charged vacuum zero mode at any real strength. An eigenvector automatically has bounded representatives in both slots. -/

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


open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

theorem no_full_mode (r:ℝ) (hr:0≤r) (v:Lp ℂ 2 (M.spaceTime μ))
    (h:v=(r:ℂ) • M.fullOp K.toEntry μ false (M.fullOp K.toEntry μ true v)) : v=0 := by
  let ρ:=M.spaceTime μ
  let g:=output ρ (M.fullEdge K.toEntry true) v
  let f:=M.slotSample K.toEntry μ false g
  have a:g.vec ρ=M.fullOp K.toEntry μ true v:=output_vec ..
  have b:f.vec ρ=M.fullOp K.toEntry μ false (g.vec ρ):=M.slot_vec ..
  have e:v=(r:ℂ) • f.vec ρ:=by rw [b,a];exact h
  have back:g.vec ρ=(r:ℂ) • M.fullOp K.toEntry μ true (f.vec ρ):=by
    rw [a,←map_smul]
    exact congrArg _ e
  have I:M.m*‖f.vec ρ‖^2≤⟪(K.toEntry.applySpace μ g).vec ρ,f.vec ρ⟫.re := by
    rw [b];exact M.joint_forward K.toEntry μ g
  have J:⟪(K.toEntry.applySpace μ g).vec ρ,f.vec ρ⟫.re≤0 := by
    rw [M.space_symmetry μ g f K,←inner_conj_symm,Complex.conj_re,back,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr (M.joint_backward K.toEntry μ f)
  have z:‖f.vec ρ‖^2≤0:=le_of_not_gt fun hz=>
    (not_lt_of_ge (I.trans J)) (mul_pos M.hm hz)
  have u:f.vec ρ=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg (f.vec ρ)])
  rw [e,u,smul_zero]

theorem full_injective (r:ℝ) (hr:0≤r) :
    Function.Injective (fun v=>v-(r:ℂ) • M.fullOp K.toEntry μ false (M.fullOp K.toEntry μ true v)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply M.no_full_mode K μ r hr
  rw [map_sub,map_sub,smul_sub]
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  simpa only [add_comm] using h

end Model

end UV.OpticalMoment
