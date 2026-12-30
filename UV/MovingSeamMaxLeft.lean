import UV.MovingSeamMaxBase

/-! The entire observed prefix on the first half, including its possible last endpoint, has the shorter slab law. -/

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

theorem predicts_left (m : ℕ) (b : Bool) {i : ℕ} (hi : i < 2^m)
    (h : Predicts (observeGrid M.half m false) (f.charged M.half.ht) K i) :
    Predicts (observeGrid M (m+1) b) (f.charged M.ht) K i := by
  intro F hF
  let G := observeGrid M.half m false
  have hm : Measurable (fun p => F (G.seq i p,G.atTime (i+1) p)) := hF.comp ((G.m i).prodMk (G.at_m (i+1)))
  have eq := h F hF
  rw [← M.charge_cut f b,lintegral_map hm (M.cut_m b),
    lintegral_map (next_m G i K hF) (M.cut_m b)] at eq
  simp_rw [fun p => prefix_left M m b p hi.le,fun p => sample_left M m b p (show i+1 ≤ 2^m from hi),
    fun p => sample_left M m b p hi.le]
  exact eq

end UV.MovingChargedDepth.Maximal
