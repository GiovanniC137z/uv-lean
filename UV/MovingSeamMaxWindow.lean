import UV.MovingSeamMaxConservative
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! An exhaustion by smooth windows strictly inside the two walls. Each continuous charged path eventually remains in a region where the window is identically one. -/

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

def middle : ℝ := 1/2

def window (n : ℕ) : ContDiffBump middle where
  rIn := 1/2 - tick (1/4) n
  rOut := 1/2 - tick (1/4) n / 2
  rIn_pos := by linarith [Probe.tick_le (T:=1/4) (by norm_num) n]
  rIn_lt_rOut := by linarith [tick_pos (T:=1/4) (by norm_num) n]

theorem window_inner (n : ℕ) : (window n).rOut < 1/2 := by
  simp only [window]
  linarith [tick_pos (T:=1/4) (by norm_num) n]

theorem interior_dist : dist x middle < 1/2 ↔ x ∈ Ioo (0:ℝ) 1 := by
  rw [Real.dist_eq,abs_lt,mem_Ioo,middle]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def core (n : ℕ) := Metric.closedBall middle (window n).rIn

theorem core_inside (n : ℕ) : core n ⊆ Ioo (0:ℝ) 1 := fun _ hx =>
  interior_dist.mp (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
    ((window n).rIn_lt_rOut.trans (window_inner n)))

theorem core_segment {n : ℕ} (hx : x ∈ core n) : uIcc middle x ⊆ core n := by
  have h := uIcc_subset_Icc (b₁:=x) (show middle ∈ Icc (middle-(window n).rIn) (middle+(window n).rIn)
    from ⟨sub_le_self _ (window n).rIn_pos.le,le_add_of_nonneg_right (window n).rIn_pos.le⟩)
  have hc (y : ℝ) : y ∈ core n ↔ y ∈ Icc (middle-(window n).rIn) (middle+(window n).rIn) := by
    rw [core,Metric.mem_closedBall,Real.dist_eq,abs_le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  exact fun y hy => (hc y).mpr (h ((hc x).mp hx) hy)

theorem in_window (ht : 0 < T) (p : RadialHistory T)
    (hp : ∀ t ∈ Icc (0:ℝ) T, p.val t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T, p.val t ∈ core n := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (p.val.continuous.dist (continuous_const (y:=middle))).continuousOn
  have hl := interior_dist.mpr (hp t ht)
  have he : Tendsto (fun n => (window n).rIn) atTop (𝓝 (1/2)) := by
    simpa only [window,sub_zero] using (tick_zero (1/4)).const_sub (1/2)
  filter_upwards [he.eventually (lt_mem_nhds hl)] with n hn
  exact fun u hu => Metric.mem_closedBall.mpr ((hm hu).trans hn.le)

end UV.MovingChargedDepth.Maximal
