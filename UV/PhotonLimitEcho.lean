import UV.PhotonLimitConserve
import UV.PhotonLimitReciprocal

/-! The normalized time correlation of each physical pair. Its free value is the projected Euclidean inner product times the Maxwell exponential. -/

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

def echo (S:Cell) (A:Input→L[ℝ] H) (k:Mode) (v w:Spatial) (t:ℝ):=
  freq S.R k*⟪A (S.pair k t v),A (S.pair k 0 w)⟫

theorem echo_rev (S:Cell) (A:Input→L[ℝ] H) (k:Mode) (v w:Spatial) (t:ℝ):
    S.echo A (rev k) v w t=S.echo A k v w t:=by rw [echo,echo,rev_freq,pair_rev,pair_rev]

def core (q v w:Spatial) (t:ℝ):=⟪trans q v,trans q w⟫*exp (-‖q‖*|t|)
abbrev trivialMap:=ContinuousLinearMap.id ℝ Input

theorem free_echo (S:Cell) (k:Mode) (v w:Spatial) (t:ℝ):
    S.echo trivialMap k v w t=core (p S.R k) v w t:=by
  rw [echo]
  simp only [trivialMap,ContinuousLinearMap.id_apply,pair_inner,Spectral.base,sub_zero]
  change _=⟪projection S.R k v,projection S.R k w⟫*exp (-freq S.R k*|t|)
  have :=freq_pos S.pos k
  field_simp

def Coherent (S:Cell) (A:Input→L[ℝ] H) (v w:Spatial):Prop:=∀ (k:Mode) (x y:Spatial) (t s:ℝ),
    ⟪A (S.spot k x v t),A (S.spot k y w s)⟫=
      (Vacuum.harmonic S.R k (x-y)).re*(S.echo A k v w (t-s)/freq S.R k)

theorem echo_div (S:Cell) (A:Input→L[ℝ] H) (k:Mode) (v w:Spatial) (t:ℝ):
    S.echo A k v w t/freq S.R k=⟪A (S.pair k t v),A (S.pair k 0 w)⟫:=
  mul_div_cancel_left₀ _ (freq_pos S.pos k).ne'

theorem free_coherent (S:Cell) (v w:Spatial):S.Coherent trivialMap v w:=by
  intro k x y t s
  rw [(free_inv S).diff,Invariant.even k _ _ _ _ _ (free_odd S _ _ _ _ _ _),echo_div]
  simp [trivialMap,pair_inner]

theorem TimeLimit.coherent (D:S.TimeLimit) (v:Spatial):S.Coherent D.A v v:=by
  intro k x y t s
  change D.cov _ _=_
  rw [D.spot_diff,echo_div]
  have a (u:Spatial):⟪D.A (S.spot k u v (t-s)),D.A (S.pair k 0 v)⟫=
      ⟪D.A (S.spot k (-u) v (t-s)),D.A (S.pair k 0 v)⟫:=by
    rw [←S.spot_zero k v 0]
    have b:=D.swap_any k k u 0 v v (t-s)
    rw [cov,cov,D.inv.diff k k 0 u,zero_sub] at b
    rw [S.spot_zero] at b ⊢
    exact b
  rw [cov,D.inv.diff,Invariant.even k _ _ _ _ _ (a _)]


end Cell
end UV.PhotonLimit
