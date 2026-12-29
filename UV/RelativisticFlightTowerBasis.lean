import UV.RelativisticFlightTowerMeasure

/-! The normalized atoms form a complete orthonormal basis. Their coefficients are exactly the original level amplitudes. -/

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
namespace Collar
variable (C:Collar)

theorem read (i:State) (f:C.H):⟪C.vector i,f⟫=(C.w i:ℂ)*f i:=by
  rw [L2.inner_def,←C.single i]
  apply integral_congr_ae
  refine ae_of_all _ fun j=>?_
  dsimp only
  rw [C.entry,RCLike.inner_apply,mul_comm]
  simp [unit,apply_ite (starRingEnd ℂ)]

theorem ortho:Orthonormal ℂ C.vector:=by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [C.read,C.entry,unit]
  have u:(C.w i:ℂ)≠0:=by exact_mod_cast (C.w_pos i).ne'
  split
  · rename_i h;subst j;exact mul_inv_cancel₀ u
  exact mul_zero _

theorem complete:⊤≤(Submodule.span ℂ (range C.vector)).topologicalClosure:=by
  apply le_of_eq
  symm
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro f h
  apply (Submodule.mem_bot ℂ).mpr
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero ℂ 2 C.ν] with i e
  rw [e]
  have z:⟪C.vector i,f⟫=0:=h (C.vector i) (Submodule.subset_span (mem_range_self _))
  rw [C.read] at z
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast (C.w_pos i).ne')

def basis:HilbertBasis State ℂ C.H:=HilbertBasis.mk C.ortho C.complete
theorem coe_basis (i:State):C.basis i=C.vector i:=by rw [basis,HilbertBasis.coe_mk]

/-- The two inverse weights in a kernel disappear against the two basis vectors. -/
theorem matrix (K:Bounded State) (i j:State):
    ⟪C.basis i,operator C.ν K (C.basis j)⟫=
      (C.w i:ℂ)*((C.w j:ℂ)*K.val i j):=by
  rw [C.coe_basis,C.coe_basis,C.read,C.all_levels (operator_coe C.ν K (C.vector j)) i,
    ←C.single j (fun z=>K.val i z)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by dsimp only;rw [C.entry,mul_comm]

end Collar
end Tower
end Model
end UV.OpticalMoment
