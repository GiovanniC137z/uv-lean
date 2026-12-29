import UV.OpticalEndpointHopMaxIntegral

/-! Low frequencies use at most one dyadic piece of each size. Squaring after the prefix decomposition costs only the number of levels. -/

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

def piece (n i:ℕ) (ν:ℝ) :=
  intervalAmplitude (grid T n i) (grid T n (i+1)) d.f ν
def level (n:ℕ) (ν:ℝ) := ∑ i∈Finset.range (2^n),‖piece d n i ν‖^2
def pool (n:ℕ) (ν:ℝ) := ∑ j∈Finset.range n,level d (j+1) ν

theorem level_nn (n:ℕ) (ν:ℝ) : 0≤level d n ν :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem pool_nn (n:ℕ) (ν:ℝ) : 0≤pool d n ν :=
  Finset.sum_nonneg fun _ _=>level_nn d _ _

theorem prefix_step {x y u v n:ℝ} (a:0≤n) (c:0≤u) (d':0≤v) (s:x^2≤n*u) (e:y^2≤v) :
    (x+y)^2≤(n+1)*(u+v) := by
  have h:2*x*y≤u+n*v:=by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul s e (sq_nonneg _) (mul_nonneg a c),sq_nonneg (u-n*v)]
  nlinarith

theorem prefix_bound (n:ℕ) {i:ℕ} (hi:i<2^n) (ν:ℝ) :
    ‖intervalAmplitude 0 (grid T n i) d.f ν‖^2≤(n:ℝ)*pool d n ν := by
  induction n generalizing i with
  | zero=>
    have a:i=0:=by rw [pow_zero] at hi;omega
    simp [a,grid_first,intervalAmplitude]
  | succ n ih=>
    rw [pow_succ] at hi
    let j:=i/2
    have l:j<2^n:=by unfold j;omega
    have a:=ih l
    have e:pool d (n+1) ν=pool d n ν+level d (n+1) ν:=Finset.sum_range_succ _ n
    rw [e,Nat.cast_succ]
    rcases (show i=2*j ∨ i=2*j+1 by unfold j;omega) with f|f
    · rw [f,grid_even]
      exact a.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (level_nn d _ _)) (pool_nn d _ _) (by positivity))
    have c:Continuous (fun t=>d.f t*UV.openingFourierWave ν t):=
      d.c.mul (UV.opening_fourier_wave_continuous _)
    have r:intervalAmplitude 0 (grid T (n+1) i) d.f ν=
        intervalAmplitude 0 (grid T n j) d.f ν+piece d (n+1) (2*j) ν := by
      rw [f,piece,grid_even]
      exact (intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
        (c.intervalIntegrable _ _)).symm
    rw [r]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (prefix_step (by positivity) (pool_nn d _ _) (level_nn d _ _) a ?_)
    exact Finset.single_le_sum (f:=fun k=>‖piece d (n+1) k ν‖^2) (fun _ _=>sq_nonneg _)
      (Finset.mem_range.mpr (by rw [pow_succ];omega))


end Magnetic

end UV.OpticalMoment
