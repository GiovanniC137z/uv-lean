import UV.PhotonLimitEchoBounds

/-! Continuous covariance matrices at a single pair of spatial sites. Positive-time, reflected, and stationary forms all use the same probes. -/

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

theorem TimeLimit.pair_times {S:Cell} (D:S.TimeLimit) (k:Mode) (v w:Spatial) (t s:ℝ):
    D.cov (S.pair k t v) (S.pair k s w)=D.cov (S.pair k (t-s) v) (S.pair k 0 w):=by
  simpa only [spot_zero] using D.spot_diff k k 0 0 v w t s

def Stationary (S:Cell) (A:Input→L[ℝ] H):Prop:=
  ∀ (k:Mode) (v:Spatial) (t s:ℝ),⟪A (S.pair k t v),A (S.pair k s v)⟫=
      ⟪A (S.pair k (t-s) v),A (S.pair k 0 v)⟫

theorem free_stationary (S:Cell):S.Stationary trivialMap:=by
  intro k v t s
  simp [trivialMap,pair_inner]

theorem TimeLimit.stationary (D:S.TimeLimit):S.Stationary D.A:=fun k v t s=>D.pair_times k v v t s

theorem Stationary.symmetry (a:S.Stationary A) (k:Mode) (v:Spatial) (t:ℝ):
    S.echo A k v v (-t)=S.echo A k v v t:=by
  have e:=a k v 0 t
  rw [zero_sub] at e
  rw [echo,echo,←e,real_inner_comm]

variable {I:Type} [Fintype I]
def packet (S:Cell) (k:Mode) (v:Spatial) (t w:I→ℝ):=∑ i,w i • S.pair k (t i) v
theorem Stationary.gram (a:S.Stationary A) (k:Mode) (v:Spatial) (t u w:I→ℝ):
    freq S.R k*⟪A (S.packet k v t w),A (S.packet k v u w)⟫=
    ∑ i,∑ j,w i*w j*S.echo A k v v (t i-u j):=by
  simp only [packet,map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,
    Finset.mul_sum,echo]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [a]
  ring

theorem Stationary.cost (a:S.Stationary A) (k:Mode) (v:Spatial) (t w:I→ℝ):
    Spectral.toe (S.echo A k v v) t w=freq S.R k*‖A (S.packet k v t w)‖^2:=by
  rw [←real_inner_self_eq_norm_sq,a.gram];rfl


end Cell
end UV.PhotonLimit
