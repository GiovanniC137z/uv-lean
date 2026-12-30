import UV.MovingSeamMaxExtend

/-! Predicting on the second half keeps every observation in the first half, including the shared radius. -/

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

theorem on_pair (b : Bool) {F : Duo M.half.T → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ p, F (M.cut b p,M.cut (!b) p) ∂f.charged M.ht) =
    ∫⁻ q, F q ∂(double M.half.ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2) := by
  rw [←oriented_arms f M b,lintegral_map hm ((M.cut_m b).prodMk (M.cut_m (!b)))]

theorem predicts_right (m : ℕ) (b : Bool) {i : ℕ} (hi : i < 2^m)
    (h : Predicts (observeGrid M.half m true) (f.charged M.half.ht) K i) :
    Predicts (observeGrid M (m+1) b) (f.charged M.ht) K (2^m+i) := by
  intro F hF
  let G := observeGrid M.half m true
  have h0 : Measurable (fun q => F (mergedSeq M.half m i q,G.atTime (i+1) q.2)) :=
    hF.comp ((mergedSeq_m M.half m i).prodMk ((G.at_m _).comp measurable_snd))
  have h1 : Measurable (fun q => ∫⁻ y, F (mergedSeq M.half m i q,y) ∂K (G.atTime i q.2)) :=
    average_m (K:=K) ((G.at_m _).comp measurable_snd) (H:=fun x => F (mergedSeq M.half m i x.1,x.2))
      (hF.comp (((mergedSeq_m M.half m i).comp measurable_fst).prodMk measurable_snd))
  have eq := h (merge f M.half m i F) (merge_m f M.half m i hF)
  rw [←extend f M.half m i hF (G.at_m _),←extend_next f M.half m i hF (G.at_m _),
    ←on_pair f M b h0,←on_pair f M b h1] at eq
  rw [Nat.add_assoc]
  simp_rw [fun p => prefix_right M m b p hi.le,
    fun p => sample_right M m b p (show i+1 ≤ 2^m from hi),
    fun p => sample_right M m b p hi.le]
  exact eq

end UV.MovingChargedDepth.Maximal
