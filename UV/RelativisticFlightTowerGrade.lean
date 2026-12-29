import UV.RelativisticFlightTowerBands

/-! A coercive indefinite inner product. The off-diagonal hopping cancels even for a nonnormal hop. The inverse is strictly signed on each onsite half. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

def grade (u:D.Space):D.Space:=WithLp.toLp 2 (u.fst,-u.snd)

theorem graded (i:Label) (u:D.Space):
    ⟪D.onsite i,D.grade u⟫=(polarity (hole i):ℂ)*⟪D.onsite i,u⟫:=by
  cases i <;> simp [D.onsite_at,atom,grade,D.plus_read,D.minus_read,hole,polarity]

theorem switch (u v:D.Space):⟪D.grade u,v⟫=⟪u,D.grade v⟫:=by
  simp [grade,WithLp.prod_inner_apply]

theorem cancels (u:D.Space):(⟪D.grade u,D.mix x u⟫).re=0:=by
  rw [WithLp.prod_inner_apply]
  change (⟪u.fst,D.bare x u.snd⟫+⟪-u.snd,(D.bare x).adjoint u.fst⟫).re=0
  rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_right,←inner_conj_symm (D.bare x u.snd),Complex.add_re,Complex.neg_re,Complex.conj_re,add_neg_cancel]

theorem cost (v f:D.Space) (h:D.domain M x v f):
    limit M x*‖v‖^2≤(⟪D.grade v,f⟫).re:=by
  have g (i:Label):⟪D.onsite i,D.grade (f-D.mix x v)⟫=
      ((|D.signed M x i|:ℝ):ℂ)*⟪D.onsite i,v⟫:=by
    rw [D.graded,h,←mul_assoc,←Complex.ofReal_mul,D.oriented]
  have a:‖v‖^2=⟪v,v⟫.re:=by
    rw [inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow]
    rfl
  have b:(⟪D.grade v,f⟫).re=⟪v,D.grade (f-D.mix x v)⟫.re:=by
    rw [←D.switch,inner_sub_right,Complex.sub_re,D.cancels,sub_zero]
  rw [a,b]
  refine hasSum_le ?_ (((D.onsite.hasSum_inner_mul_inner v v).mapL Complex.reCLM).mul_left _)
    ((D.onsite.hasSum_inner_mul_inner v _).mapL Complex.reCLM)
  intro i
  simp only [Complex.reCLM_apply]
  rw [g,mul_left_comm,Complex.re_ofReal_mul,←inner_conj_symm (D.onsite i),Complex.mul_conj,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (D.signed_ge M x _) (Complex.normSq_nonneg _)

end Hop
end Tower
end Model
end UV.OpticalMoment
