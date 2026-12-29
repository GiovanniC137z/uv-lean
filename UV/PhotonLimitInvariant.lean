import UV.PhotonLimitTurnPair
import UV.PhotonLimitSeparate

/-! A spatially translation-invariant covariance pairs only equal or opposite nonzero reciprocal sites. This argument treats the free and tilted laws together. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable {S:Cell} {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A:Input→L[ℝ] H}

def Invariant (S:Cell) (A:Input→L[ℝ] H):Prop:=
  ∀ (x:Spatial) (u v:Input),⟪A (S.rotateProbe x u),A (S.rotateProbe x v)⟫=⟪A u,A v⟫

theorem free_inv (S:Cell):Invariant S (ContinuousLinearMap.id ℝ Input):=fun x u v=>
  (S.rotateProbe x).inner_map_map u v
theorem TimeLimit.inv (D:S.TimeLimit):Invariant S D.A:=fun x u v=>D.space_pair u v x

theorem even_translate (S:Cell) (x y:Spatial) (k:Mode) (t:ℝ) (v:Spatial):
    S.rotateProbe x (S.spot k y v t)+S.rotateProbe (-x) (S.spot k y v t)=
      (2*(Vacuum.harmonic S.R k x).re) • S.spot k y v t:=by
  have e:=congrArg (S.rotateProbe y) (S.even_spot k x v t)
  rw [map_add,spot_add,spot_add,map_smul,add_comm y x,add_comm y (-x)] at e
  rw [spot_add,spot_add]
  exact e

variable (a:Invariant S A)
include a
theorem Invariant.move (x:Spatial) (u v:Input):
    ⟪A (S.rotateProbe x u),A v⟫=⟪A u,A (S.rotateProbe (-x) v)⟫:=by
  rw [←a x u (S.rotateProbe (-x) v),turn_add,add_neg_cancel,turn_zero]

theorem Invariant.off {k l:Mode} (e:l≠k) (d:l≠rev k) (x y v w:Spatial) (t s:ℝ):
    ⟪A (S.spot k x v t),A (S.spot l y w s)⟫=0:=by
  obtain ⟨u,b⟩:=separate_pair S.pos e d
  have q:⟪A (S.rotateProbe u (S.spot k x v t)+S.rotateProbe (-u) (S.spot k x v t)),A (S.spot l y w s)⟫=
      ⟪A (S.spot k x v t),A (S.rotateProbe u (S.spot l y w s)+S.rotateProbe (-u) (S.spot l y w s))⟫:=by
    rw [map_add,map_add,inner_add_left,inner_add_right,a.move,a.move,neg_neg,add_comm]
  rw [even_translate,even_translate,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right] at q
  exact (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr q))).resolve_left (by
    intro h;apply b;linarith)


end Cell
end UV.PhotonLimit
