import UV.MovingSeamMaxSequence

/-! When the second half is traversed, the reversed half-path starts at the same middle radius. This value is available in every prefix of that half. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping UV.OpticalMoment.Model UV.OpticalMoment.Product
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}

theorem seq_value (m : ℕ) (b : Bool) (i : ℕ) (p : M.Path) (k : ℕ) :
    (observeGrid M m b).seq i p k = (observeGrid M m b).atTime (i-k) p := by
  rw [sample]; rfl

theorem prefix_left (m : ℕ) (b : Bool) (p : M.Path) {i : ℕ} (hi : i ≤ 2^m) :
    (observeGrid M (m+1) b).seq i p = (observeGrid M.half m false).seq i (M.cut b p) := by
  funext k
  rw [seq_value,seq_value,sample_left _ _ _ _ (by omega)]

theorem prefix_end (m i : ℕ) (p : M.Path) :
    (observeGrid M m true).seq i p i = p.val M.T := by
  simp [observeGrid,stamp]

def concat (m i : ℕ) (u : M.Path) (h : History) : History := fun k =>
  if k ≤ i then h k else (observeGrid M m false).seq (2^m) u (k-i)

theorem concat_m (m i : ℕ) : Measurable (Function.uncurry (concat M m i)) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk : k ≤ i
  · simp only [Function.uncurry,concat,if_pos hk]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [Function.uncurry,concat,if_neg hk]
    exact (measurable_pi_apply _).comp (((observeGrid M m false).m _).comp measurable_fst)

theorem prefix_right (m : ℕ) (b : Bool) (p : M.Path) {i : ℕ} (hi : i ≤ 2^m) :
    (observeGrid M (m+1) b).seq (2^m+i) p = concat M.half m i (M.cut b p)
      ((observeGrid M.half m true).seq i (M.cut (!b) p)) := by
  funext k
  rw [seq_value,concat]
  split_ifs with hk
  · rw [seq_value,show 2^m+i-k = 2^m+(i-k) by omega]
    exact sample_right _ _ _ _ (by omega)
  rw [seq_value,show 2^m+i-k = 2^m-(k-i) by omega]
  exact sample_left _ _ _ _ (by omega)

end UV.MovingChargedDepth.Maximal
