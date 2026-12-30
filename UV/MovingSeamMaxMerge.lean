import UV.MovingSeamMaxArms

/-! Combine both histories before evaluating the next radius. The first half is integrated conditionally on the initial value in the second half's history. -/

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

def merge (m i : ℕ) (F : History × ℝ → ℝ≥0∞) (q : History × ℝ) :=
  ∫⁻ u, arm f (q.1 i) u * F (concat M m i u q.1,q.2) ∂branch M.ht (q.1 i)

theorem merge_m (m i : ℕ) {F : History × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (merge f M m i F) := by
  have hm : Measurable (fun q : History × ℝ => q.1 i) := (measurable_pi_apply _).comp measurable_fst
  refine average_m (K:=branch M.ht) hm
    (H := fun w => arm f (w.1.1 i) w.2 * F (concat M m i w.2 w.1.1,w.1.2)) ?_
  exact ((arm_m f M.ht).comp ((hm.comp measurable_fst).prodMk measurable_snd)).mul
    (hF.comp (((concat_m M m i).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)))

theorem merge_swap (m i : ℕ) {F : History × ℝ → ℝ≥0∞} (hF : Measurable F)
    (h : History) (μ : Measure ℝ) [SFinite μ] :
    (∫⁻ y, merge f M m i F (h,y) ∂μ) =
    ∫⁻ u, arm f (h i) u * (∫⁻ y, F (concat M m i u h,y) ∂μ) ∂branch M.ht (h i) := by
  have hu : Measurable (fun u => concat M m i u h) :=
    (concat_m M m i).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun q : ℝ × M.Path => arm f (h i) q.2 * F (concat M m i q.2 h,q.1)) :=
    ((arm_m f M.ht).comp (measurable_const.prodMk measurable_snd)).mul
      (hF.comp ((hu.comp measurable_snd).prodMk measurable_fst))
  dsimp only [merge]
  rw [lintegral_lintegral_swap (μ:=μ) (ν:=branch M.ht (h i)) (f:=fun y u => arm f (h i) u * F (concat M m i u h,y)) hm.aemeasurable]
  apply lintegral_congr
  intro u
  exact lintegral_const_mul _ (show Measurable (fun y => F (concat M m i u h,y)) from
    hF.comp (measurable_const.prodMk measurable_id))

end UV.MovingChargedDepth.Maximal
