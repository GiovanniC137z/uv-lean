import UV.RelativisticFlightTowerIdentity
import UV.RelativisticFlightTowerRate
import UV.ThermalCompactSpectrum
import UV.TowerPolarization

/-! The particle–hole Hilbert space and its full onsite orthonormal basis. Both signs retain all optical levels. -/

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

abbrev Space:=WithLp 2 (D.C.H × D.C.H)
abbrev Label:=State ⊕ State
def plus (u:D.C.H):D.Space:=WithLp.toLp 2 (u,0)
def minus (u:D.C.H):D.Space:=WithLp.toLp 2 (0,u)

theorem plus_read (u:D.C.H) (v:D.Space):⟪D.plus u,v⟫=⟪u,v.fst⟫:=by
  simp [plus,WithLp.prod_inner_apply]
theorem minus_read (u:D.C.H) (v:D.Space):⟪D.minus u,v⟫=⟪u,v.snd⟫:=by
  simp [minus,WithLp.prod_inner_apply]
theorem norm_plus (u:D.C.H):‖D.plus u‖=‖u‖:=by
  simp [plus]
theorem norm_minus (u:D.C.H):‖D.minus u‖=‖u‖:=by
  simp [minus]

def atom:Label→D.Space
  | .inl i=>D.plus (D.C.basis i)
  | .inr i=>D.minus (D.C.basis i)

theorem atom_orth:Orthonormal ℂ D.atom:=by
  apply orthonormal_iff_ite.mpr
  rintro (i|i) (j|j) <;>
    simp [atom,plus,minus,WithLp.prod_inner_apply,orthonormal_iff_ite.mp D.C.basis.orthonormal]

theorem halves {v w:D.Space} (a:v.fst=w.fst) (b:v.snd=w.snd):v=w:=
  congrArg (WithLp.toLp 2) (Prod.ext a b)

theorem basis_ext {Y J:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (b:HilbertBasis J ℂ Y) {v w:Y} (e:∀ i,⟪b i,v⟫=⟪b i,w⟫):v=w:=by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply]
  exact e i

theorem atom_total:⊤≤(Submodule.span ℂ (range D.atom)).topologicalClosure:=by
  apply le_of_eq
  symm
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro v h
  have a (i:Label):⟪D.atom i,v⟫=0:=h _ (Submodule.subset_span (mem_range_self i))
  apply (Submodule.mem_bot ℂ).mpr
  apply D.halves
  · apply basis_ext D.C.basis
    intro i
    simpa only [atom,D.plus_read,WithLp.zero_fst,inner_zero_right] using a (.inl i)
  apply basis_ext D.C.basis
  intro i
  simpa only [atom,D.minus_read,WithLp.zero_snd,inner_zero_right] using a (.inr i)

def onsite:HilbertBasis Label ℂ D.Space:=HilbertBasis.mk D.atom_orth D.atom_total
theorem onsite_at (i:Label):D.onsite i=D.atom i:=by rw [onsite,HilbertBasis.coe_mk]

def mix (x:S):D.Space→ₗ[ℂ]D.Space where
  toFun v:=WithLp.toLp 2 (D.bare x v.snd,(D.bare x).adjoint v.fst)
  map_add' u v:=D.halves (by simp) (by simp)
  map_smul' r v:=D.halves (by simp) (by simp)

theorem mix_self (v w:D.Space):⟪D.mix x v,w⟫=⟪v,D.mix x w⟫:=by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪D.bare x v.snd,w.fst⟫+⟪(D.bare x).adjoint v.fst,w.snd⟫=
    ⟪v.fst,D.bare x w.snd⟫+⟪v.snd,(D.bare x).adjoint w.fst⟫
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,add_comm]

end Hop
end Tower
end Model
end UV.OpticalMoment
