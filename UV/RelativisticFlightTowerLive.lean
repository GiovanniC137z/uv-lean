import UV.RelativisticFlightTowerEnergy

/-! Injectivity along the full nonnegative ray of Schur couplings. The two signed slots use adjoint hops. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

theorem no_full_mode (r:ℝ) (hr:0≤r) (v:Lp ℂ 2 (M.spaceTime μ))
    (h:v=(r:ℂ) • R.fullOp K μ false (R.fullOp K.dagger μ true v)) : v=0 := by
  let ρ:=M.spaceTime μ
  let g:=output ρ (R.fullEdge K.dagger true) v
  let f:=R.slotSample K μ false g
  have a:g.vec ρ=R.fullOp K.dagger μ true v:=output_vec ..
  have b:f.vec ρ=R.fullOp K μ false (g.vec ρ):=R.slot_vec ..
  have e:v=(r:ℂ) • f.vec ρ:=by rw [b,a];exact h
  have back:g.vec ρ=(r:ℂ) • R.fullOp K.dagger μ true (f.vec ρ):=by
    rw [a,←map_smul]
    exact congrArg _ e
  have I:M.m*‖f.vec ρ‖^2≤⟪(K.applySpace μ g).vec ρ,f.vec ρ⟫.re := by
    rw [b];exact R.joint_forward K μ g
  have J:⟪(K.applySpace μ g).vec ρ,f.vec ρ⟫.re≤0 := by
    rw [M.space_duality K μ g f,←inner_conj_symm,Complex.conj_re,back,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr (R.joint_backward K.dagger μ f)
  have z:‖f.vec ρ‖^2≤0:=le_of_not_gt fun hz=>
    (not_lt_of_ge (I.trans J)) (mul_pos M.hm hz)
  have u:f.vec ρ=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg (f.vec ρ)])
  rw [e,u,smul_zero]

theorem full_injective (r:ℝ) (hr:0≤r) :
    Function.Injective (fun v=>v-(r:ℂ) • R.fullOp K μ false (R.fullOp K.dagger μ true v)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply R.no_full_mode K μ r hr
  rw [map_sub,map_sub,smul_sub]
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  simpa only [add_comm] using h

end Rates
end Tower
end Model
end UV.OpticalMoment
