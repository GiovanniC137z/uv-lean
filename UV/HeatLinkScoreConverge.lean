import UV.HeatLinkScoreLog
import UV.HeatLinkScoreDerivatives

/-! Stability of the ordinary score and Hessian when both sampled inputs converge uniformly. All admissible sequences use the same volume and mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.BoundedHop UV.HeatBulk.Variation
variable {a m R : ℝ} {b : Frame} (F B : Connection b) (e : ℝ) (ha : 0 < a)
variable {I : Type} {l : Filter I} {X Y : I → Connection b}
  (hx : UniformField X l F) (hy : UniformField Y l B) (hb : Spaced b)
include hy

theorem bounded_eventually :
    ∀ᶠ i in l, ∀ x, ‖(Y i).A x‖ ≤ 1 + B.M := by
  filter_upwards [hy 1 zero_lt_one] with i hi
  intro x
  simpa only [sub_add_cancel] using (norm_add_le ((Y i).A x-B.A x) (B.A x)).trans
    (add_le_add (hi x) (B.hb x))

include hx hb

theorem weights (t : ℝ) :
    Tendsto (fun i => weight (X i) (Y i) e ha m t) l (𝓝 (weight F B e ha m t)) :=
  weight_limit hb ha e m (shift_limit hx hy t)

theorem jets [l.NeBot] (n : ℕ) :
    Tendsto (fun i => iteratedDeriv n (weight (X i) (Y i) e ha m) 0) l
      (𝓝 (iteratedDeriv n (weight F B e ha m) 0)) := by
  apply all_derivatives (fun i => smooth_weight (X i) (Y i) e ha)
    (smooth_weight F B e ha) _ (weights F B e ha hx hy hb)
  intro k
  refine ⟨cap b ha m e (1+B.M) k,?_⟩
  filter_upwards [bounded_eventually B hy] with i hi
  exact uniform_jet (X i) (Y i) e ha (add_nonneg zero_le_one B.hm) hi k

variable [l.NeBot]

theorem speeds :
    Tendsto (fun i => speed (X i) (Y i) e ha m) l (𝓝 (speed F B e ha m)) := by
  simp only [speed_formula]
  exact (jets F B e ha hx hy hb 1).div (weights F B e ha hx hy hb 0)
    (zero_lt_one.trans_le (weight_positive ..)).ne'

theorem hessians :
    Tendsto (fun i => second (X i) (Y i) e ha m) l (𝓝 (second F B e ha m)) := by
  simp only [hessian_formula]
  exact ((jets F B e ha hx hy hb 2).div (weights F B e ha hx hy hb 0)
    (zero_lt_one.trans_le (weight_positive ..)).ne').sub ((speeds F B e ha hx hy hb).pow 2)


end UV.HeatBulk.Score
