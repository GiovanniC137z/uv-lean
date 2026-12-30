import UV.MovingSeamMaxMerge

/-! Condition on the shared radius while integrating the combined history of the two half-paths. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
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
variable {K : Kernel ℝ ℝ} [IsMarkovKernel K]

def mergedSeq (m i : ℕ) (q : Duo M.T) :=
  concat M m i q.1 ((observeGrid M m true).seq i q.2)

theorem mergedSeq_m (m i : ℕ) : Measurable (mergedSeq M m i) :=
  (concat_m M m i).comp (measurable_fst.prodMk (((observeGrid M m true).m i).comp measurable_snd))

theorem extend (m i : ℕ) {F : History × ℝ → ℝ≥0∞} (hF : Measurable F)
    {Y : M.Path → ℝ} (hY : Measurable Y) :
    (∫⁻ q, F (mergedSeq M m i q,Y q.2)
      ∂(double M.ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2)) =
    ∫⁻ v, merge f M m i F ((observeGrid M m true).seq i v,Y v) ∂f.charged M.ht := by
  have hm : Measurable (fun q => F (mergedSeq M m i q,Y q.2)) :=
    hF.comp ((mergedSeq_m M m i).prodMk (hY.comp measurable_snd))
  rw [arm_fold f M.ht hm]
  apply lintegral_congr
  intro v
  simp only [merge,mergedSeq,prefix_end]

theorem extend_next (m i : ℕ) {F : History × ℝ → ℝ≥0∞} (hF : Measurable F)
    {Y : M.Path → ℝ} (hY : Measurable Y) :
    (∫⁻ q, ∫⁻ y, F (mergedSeq M m i q,y) ∂K (Y q.2)
      ∂(double M.ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2)) =
    ∫⁻ v, ∫⁻ y, merge f M m i F ((observeGrid M m true).seq i v,y) ∂K (Y v)
      ∂f.charged M.ht := by
  have hm : Measurable (fun q : Duo M.T => ∫⁻ y, F (mergedSeq M m i q,y) ∂K (Y q.2)) :=
    average_m (K:=K) (hY.comp measurable_snd) (H:=fun x => F (mergedSeq M m i x.1,x.2))
      (hF.comp (((mergedSeq_m M m i).comp measurable_fst).prodMk measurable_snd))
  rw [arm_fold f M.ht hm]
  apply lintegral_congr
  intro v
  rw [merge_swap f M m i hF]
  simp only [mergedSeq,prefix_end]

end UV.MovingChargedDepth.Maximal
