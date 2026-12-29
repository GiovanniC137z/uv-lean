import UV.RelativisticFlightTowerSeed

/-! A norm identity for series of orthogonal one-fermion vectors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem expense (f:J→H) (u:H) (s:HasSum f u) (h:∀ i j,i≠j→⟪f i,f j⟫=0):
    HasSum (fun i=>‖f i‖^2) (‖u‖^2):=by
  classical
  have w (t:Finset J):‖∑ i∈t,f i‖^2=∑ i∈t,‖f i‖^2:=by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),sum_inner,map_sum]
    refine Finset.sum_congr rfl fun i hi=>?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j _ g=>h i j g.symm),
      ←norm_sq_eq_re_inner]
  exact (s.norm.pow 2).congr' (Eventually.of_forall w)

theorem distinct [LinearOrder J] {i j:J} (h:i≠j):
    ⟪star (lower i) (seed J),star (lower j) (seed J)⟫=0:=by
  rw [one i,one j,lp.inner_single_left]
  simp [h]

theorem unit_one [LinearOrder J] (i:J):
    ‖star (lower i) (seed J)‖=1:=by rw [one i,lp.norm_single (by norm_num),norm_one]

end Model.Tower.Sea
end UV.OpticalMoment
