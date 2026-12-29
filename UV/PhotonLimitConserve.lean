import UV.PhotonLimitInvariant

/-! On each reciprocal pair the symmetric part of the two-point function is exactly the cosine multiplier. Spatial offsets always enter by their difference. -/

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

variable (a:Invariant S A)
include a

theorem Invariant.diff (k l:Mode) (x y v w:Spatial) (t s:ℝ):
    ⟪A (S.spot k x v t),A (S.spot l y w s)⟫=
      ⟪A (S.spot k (x-y) v t),A (S.pair l s w)⟫:=by
  rw [←a (-y),spot_add,spot_add,neg_add_cancel,spot_zero,sub_eq_add_neg,add_comm]

omit a in
theorem Invariant.even (k:Mode) (x v w:Spatial) (t s:ℝ)
    (c:⟪A (S.spot k x v t),A (S.pair k s w)⟫=
      ⟪A (S.spot k (-x) v t),A (S.pair k s w)⟫):
    ⟪A (S.spot k x v t),A (S.pair k s w)⟫=
      (Vacuum.harmonic S.R k x).re*⟪A (S.pair k t v),A (S.pair k s w)⟫:=by
  have e:=congrArg (fun u=>⟪A u,A (S.pair k s w)⟫) (S.even_spot k x v t)
  simp only [map_add,map_smul,inner_add_left,real_inner_smul_left,←c] at e
  linarith

omit a in
theorem free_odd (S:Cell) (k:Mode) (x v w:Spatial) (t s:ℝ):
    ⟪S.spot k x v t,S.pair k s w⟫=⟪S.spot k (-x) v t,S.pair k s w⟫:=by
  simp [spot,pair_def,map_add,rotary_row,inner_add_left,inner_add_right,real_inner_smul_left,
    phase_neg,rows]


end Cell
end UV.PhotonLimit
