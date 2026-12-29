import UV.OpticalEndpointArbitraryStep

/-! The Hilbert space hopping pair is symmetric in space and opposite in its two time directions. -/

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
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

variable (f g:AllStrength.Sample (ℝ × X))

theorem space_action (t:ℝ) :
    ((K.applySpace μ f).atX t).vec μ=operator μ (K.atTime t) ((f.atX t).vec μ) := by
  symm
  apply AllStrength.Sample.uniq
  filter_upwards [operator_coe μ (K.atTime t) ((f.atX t).vec μ)] with x hx
  rw [hx]
  apply integral_congr_ae
  filter_upwards [(f.atX t).rep μ] with y hy
  rw [hy];rfl

theorem space_duality :
    ⟪(K.applySpace μ f).vec (M.spaceTime μ),g.vec (M.spaceTime μ)⟫=
    ⟪f.vec (M.spaceTime μ),(K.dagger.applySpace μ g).vec (M.spaceTime μ)⟫ := by
  rw [AllStrength.Sample.inner_space,AllStrength.Sample.inner_space]
  apply integral_congr_ae
  refine ae_of_all _ fun t=>?_
  dsimp only
  rw [space_action,space_action,K.space_pair]

theorem space_symmetry (L:Background X) :
    ⟪(L.applySpace μ f).vec (M.spaceTime μ),g.vec (M.spaceTime μ)⟫=
    ⟪f.vec (M.spaceTime μ),(L.applySpace μ g).vec (M.spaceTime μ)⟫ := by
  rw [M.space_duality,L.self]

theorem joint_forward :
    M.m*‖M.fullOp K μ false (f.vec (M.spaceTime μ))‖^2 ≤
      RCLike.re ⟪(K.applySpace μ f).vec (M.spaceTime μ),M.fullOp K μ false (f.vec (M.spaceTime μ))⟫ := by
  let a:=K.applySpace μ f
  let b:=M.slotSample K μ false f
  rw [←M.slot_vec,AllStrength.Sample.mass_time,AllStrength.Sample.inner_time,
      ←integral_re (a.inner_time_int M.slab μ b),←integral_const_mul]
  apply integral_mono ((b.mass_time_int M.slab μ).const_mul _) (a.inner_time_int M.slab μ b).re
  intro x
  change M.m*‖(b.atY x).vec M.slab‖^2≤⟪(a.atY x).vec M.slab,(b.atY x).vec M.slab⟫.re
  unfold b
  rw [(M.slot_slice K μ f x).1]
  exact M.time_mass_nonneg _

theorem joint_backward :
    RCLike.re ⟪(K.applySpace μ f).vec (M.spaceTime μ),M.fullOp K μ true (f.vec (M.spaceTime μ))⟫≤0 := by
  let a:=K.applySpace μ f
  let b:=M.slotSample K μ true f
  rw [←M.slot_vec,AllStrength.Sample.inner_time,←integral_re (a.inner_time_int M.slab μ b)]
  apply integral_nonpos
  intro x
  let h:=(a.atY x).vec M.slab
  change ⟪h,(b.atY x).vec M.slab⟫.re≤0
  have e:⟪h,M.Qleg h⟫=conj ⟪h,M.Pleg h⟫ := by
    rw [operator_transpose_pair M.slab M.forwardLeg,inner_conj_symm]
  have c:(b.atY x).vec M.slab= -M.Qleg h :=(M.slot_slice K μ f x).2
  rw [c,inner_neg_right,e,Complex.neg_re,Complex.conj_re]
  exact neg_nonpos.mpr ((mul_nonneg M.hm.le (sq_nonneg _)).trans (M.time_mass_nonneg _))

end Model

end UV.OpticalMoment
