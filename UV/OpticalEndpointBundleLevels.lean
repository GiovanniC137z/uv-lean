import UV.OpticalEndpointBundlePrefix

/-! The frequency integral at a whole dyadic level is independent of its resolution. Every cell pays exactly its share of the time mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open Gap Hopping.Window UV.MovingChargedDepth
variable {T:ℝ} (ht:0<T) (d:Data T)

theorem level_m (n:ℕ) : Measurable (level d n) :=
  Finset.measurable_fun_sum _ fun _ _=>(amplitude_measurable _ _ _ d.c.measurable).norm.pow_const 2

theorem pool_m (n:ℕ) : Measurable (pool d n) :=
  Finset.measurable_fun_sum _ fun _ _=>level_m d _

def signal := (2*π)*(∫ t in Ioc (0:ℝ) T,‖d.f t‖^2)

theorem signal_nn : 0≤signal d := mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _)

include ht
theorem grid_lt (n i:ℕ) : grid T n i<grid T n (i+1):=by
  rw [←sub_pos,grid_length]
  exact step_pos ht _

theorem level_cost (n:ℕ) :
    Integrable (level d n) ∧ (∫ ν,level d n ν)=signal d := by
  have a (i:ℕ) : Integrable (fun ν=>‖piece d n i ν‖^2):=
    (interval_parseval (grid_lt ht n i) _ d.c.measurable d.B d.b).1
  have k (i:ℕ) : (∫ ν,‖piece d n i ν‖^2)=
      2*π*(∫ t in grid T n i..grid T n (i+1),‖d.f t‖^2):=by
    rw [intervalIntegral.integral_of_le (grid_lt ht n i).le]
    exact (interval_parseval (grid_lt ht n i) _ d.c.measurable d.B d.b).2
  refine ⟨integrable_finset_sum _ (fun i _=>a i),?_⟩
  unfold level
  rw [integral_finset_sum _ (fun i _=>a i)]
  simp_rw [k]
  rw [←Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _=>(d.c.norm.pow 2).intervalIntegrable _ _),grid_first,grid_last,
    intervalIntegral.integral_of_le ht.le]
  rfl

theorem pool_cost (n:ℕ) :
    (∫⁻ ν,ENNReal.ofReal (pool d n ν))=ENNReal.ofReal (n*signal d) := by
  have h (i:ℕ) : Integrable (level d (i+1)):=(level_cost ht d _).1
  unfold pool
  rw [←ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ (fun i _=>h i))
    (ae_of_all _ (pool_nn d n)),integral_finset_sum _ (fun i _=>h i)]
  simp only [(level_cost ht d _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul]


end Magnetic

end UV.OpticalMoment
