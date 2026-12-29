import UV.RelativisticFlightTowerDouble

/-! The actual graph of the unbounded two-slot multiplier plus the bounded hop. Symmetry is proved by pairing on the onsite basis. -/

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

def signed (M:Model) (x:S):Label→ℝ
  | .inl i=>(D.rates M x).speed i
  | .inr i=> -(D.rates M x).speed i

def limit (M:Model) (x:S):=MassTower.energy M.m x
theorem limit_pos:0<limit M x:=by
  have a:=M.hm
  unfold limit MassTower.energy RevisionPairThreshold.massiveEnergy
  positivity

theorem gap (i:State):limit M x≤(D.rates M x).speed i:=by
  unfold limit MassTower.energy RevisionPairThreshold.massiveEnergy rates Flight.energy
  apply Real.sqrt_le_sqrt
  linarith only [pow_le_pow_left₀ M.hm.le (D.mass_ge M i) 2]

def domain (M:Model) (x:S) (v w:D.Space):Prop:=∀ i,⟪D.onsite i,w-D.mix x v⟫=
  (D.signed M x i:ℂ)*⟪D.onsite i,v⟫

theorem symmetry {u v r s:D.Space} (h:D.domain M x u r) (k:D.domain M x v s):⟪r,v⟫=⟪u,s⟫:=by
  have a:⟪r-D.mix x u,v⟫=⟪u,s-D.mix x v⟫:=by
    rw [←D.onsite.tsum_inner_mul_inner,←D.onsite.tsum_inner_mul_inner u]
    apply tsum_congr
    intro i
    rw [←inner_conj_symm (r-D.mix x u),h,k,map_mul,Complex.conj_ofReal,inner_conj_symm]
    ring
  rw [inner_sub_left,inner_sub_right,D.mix_self] at a
  exact sub_left_inj.mp a

theorem mapped {u v f g:D.Space} (a:D.domain M x u f) (b:D.domain M x v g):
    D.domain M x (u+v) (f+g):=by
  intro i
  rw [map_add,add_sub_add_comm,inner_add_right,inner_add_right,a,b,mul_add]

theorem scale {u f:D.Space} (a:D.domain M x u f) (c:ℂ):
    D.domain M x (c • u) (c • f):=by
  intro i
  rw [map_smul,←smul_sub,inner_smul_right,inner_smul_right,a,mul_left_comm]

theorem unique_value {u f g:D.Space} (a:D.domain M x u f) (b:D.domain M x u g):f=g:=by
  apply basis_ext D.onsite
  intro i
  exact sub_left_inj.mp (by rw [←inner_sub_right,←inner_sub_right,a,b] :
    ⟪D.onsite i,f⟫-⟪D.onsite i,D.mix x u⟫=⟪D.onsite i,g⟫-⟪D.onsite i,D.mix x u⟫)

def value (M:Model) (x:S) (i:Label):=(D.signed M x i:ℂ) • D.onsite i+D.mix x (D.onsite i)
theorem value_domain (i:Label):D.domain M x (D.onsite i) (D.value M x i):=by
  intro j
  rw [value,add_sub_cancel_right,inner_smul_right,orthonormal_iff_ite.mp D.onsite.orthonormal]
  split
  · subst j;rfl
  simp

end Hop
end Tower
end Model
end UV.OpticalMoment
