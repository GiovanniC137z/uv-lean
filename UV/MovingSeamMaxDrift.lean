import UV.MovingSeamMaxSummable

/-! A single pathwise error controls the drift at every mesh point, including the two endpoints. The bound tends to zero almost surely. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def adjustments (φ : ℝ → ℝ) (m : ℕ) (p : M.Path) (i : ℕ) :=
  offset (kernel f M.ht m) φ ((observeGrid M m false).atTime i p)

def driftCost (φ : ℝ → ℝ) (m : ℕ) (p : M.Path) :=
  ∑ i ∈ Finset.range (2^m+1), (adjustments f M φ m p i)^4

def driftSize (φ : ℝ → ℝ) (m : ℕ) (p : M.Path) := √(√(driftCost f M φ m p))

theorem adjustment_bound (φ : ℝ → ℝ) (m : ℕ) (p : M.Path) {i : ℕ} (hi : i ≤ 2^m) :
    |adjustments f M φ m p i| ≤ driftSize f M φ m p := by
  have h : (adjustments f M φ m p i)^4 ≤ driftCost f M φ m p :=
    Finset.single_le_sum (f:=fun j => (adjustments f M φ m p j)^4) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq_eq_abs] at h1
  exact h1

theorem adjustments_small (hφ : Small φ) (m i : ℕ) :
    Small (fun p => adjustments f M φ m p i) :=
  (hφ.offset (kernel f M.ht m)).comp ((observeGrid M m false).at_m i)

theorem drift_decay (hφ : Small φ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ m, Fourth (edgeLaw f (tick_pos M.ht m)) φ (C*(tick M.T m)^2)) :
    ∀ᵐ p ∂f.charged M.ht, Tendsto (fun m => driftSize f M φ m p) atTop (𝓝 0) := by
  have hm (m) : Measurable (driftCost f M φ m) :=
    Finset.measurable_fun_sum _ fun i _ => ((adjustments_small f M hφ m i).pow 4).m
  have hi (m i) := ((adjustments_small f M hφ m i).pow 4).integrable (f.charged M.ht)
  have hj (m) : Integrable (driftCost f M φ m) (f.charged M.ht) :=
    integrable_finset_sum _ fun i _ => hi m i
  have hn (m p) : 0 ≤ driftCost f M φ m p := Finset.sum_nonneg (fun _ _ => by positivity)
  have hh : Summable (fun m => ∫ p, driftCost f M φ m p ∂f.charged M.ht) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg (hn m)) ?_
      ((dyadic_sum M.T).mul_left (2*C*M.T))
    intro m
    unfold driftCost
    rw [integral_finset_sum _ (fun i _ => hi m i)]
    refine le_trans (Finset.sum_le_sum (g:=fun _ => C*(tick M.T m)^2)
      (fun i h => drift f M m hφ (hd m) false (Nat.le_of_lt_succ (Finset.mem_range.mp h)))) ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact count_bound hC m
  filter_upwards [vanishing_sum hm hj hn hh] with p hp
  simpa only [driftSize,sqrt_zero] using hp.sqrt.sqrt

end UV.MovingChargedDepth.Maximal
