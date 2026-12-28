import UV.ExchangeDepthWindow
import UV.ExchangeDepthOccupation

/-! Read a continuous history at the right time of the dyadic cell containing each physical point. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.OpticalPairVolume.near_le from UV.NeutralTipContinuousPath
abbrev MeshVec (n : ℕ) := Fin (2^n+1) → ℝ

def projectGrid (n : ℕ) (p : RadialHistory T) : MeshVec n :=
  fun i => p.val (gridTime T n i.val)

def cellIndex (T : ℝ) (n : ℕ) (v : ℝ) : Fin (2^n+1) :=
  ⟨min ⌊(2:ℝ)^n*((T-v)/T)⌋₊ (2^n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem cellIndex_meas (T : ℝ) (n : ℕ) : Measurable (cellIndex T n) := by
  let f (j : ℕ) := (⟨min j (2^n),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (2^n+1))
  exact (measurable_of_countable f).comp (show Measurable (fun v:ℝ=>⌊(2:ℝ)^n*((T-v)/T)⌋₊) by fun_prop)

theorem proj_meas (n : ℕ) : Measurable (@projectGrid T n) :=
  measurable_pi_lambda _ fun _ => meas_read _

theorem grid_val (p : RadialHistory T) (hT : 0<T) {v : ℝ} (hv : v∈Icc (0:ℝ) T) :
    Tendsto (fun n => projectGrid n p (cellIndex T n v)) atTop (𝓝 (p.val v)) := by
  have h := sample_limit p (slabCoord hT hv)
  rw [coord_eq hT hv] at h
  apply h.congr
  intro n
  have le := UV.OpticalPairVolume.near_le (slabCoord hT hv) n
  change ⌊(2:ℝ)^n*((T-v)/T)⌋₊ ≤ 2^n at le
  dsimp only [projectGrid,cellIndex]
  rw [min_eq_left le]
  rfl

theorem mesh_dist (hT : 0<T) (n : ℕ) :
    (neutralContinuousRadialLaw hT).map (projectGrid n) =
      (neutralDyadicGrid T n).map (fun p => fun i : Fin (2^n+1) => p i) :=
  neutral_continuous_radial_grid hT n

def gridClock (T : ℝ) (n : ℕ) (N : ℝ→ℝ) (x : MeshVec n) :=
  ∫ v,N v^2 * (x (cellIndex T n v))⁻¹^8 ∂slab T

theorem cell_eval (T : ℝ) (n : ℕ) :
    Measurable (fun q : MeshVec n × ℝ => q.1 (cellIndex T n q.2)) := by
  have h : Measurable (fun q : Fin (2^n+1) × MeshVec n => q.2 q.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact h.comp (((cellIndex_meas T n).comp measurable_snd).prodMk measurable_fst)

theorem gridClock_meas (T : ℝ) (n : ℕ) {N : ℝ→ℝ} (m : Measurable N) :
    Measurable (gridClock T n N) :=
  (((m.comp measurable_snd).pow_const (2:ℕ)).mul ((cell_eval T n).inv.pow_const (8:ℕ))
    ).stronglyMeasurable.integral_prod_right'.measurable

theorem gridClock_nn (T : ℝ) (n : ℕ) (N : ℝ→ℝ) (x : MeshVec n) :
    0≤gridClock T n N x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (by positivity)

end UV.BandExchange
