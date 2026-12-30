import UV.MovingSeamMaxPredict
import UV.MovingSeamMaxTransition

/-! Disintegration on a single time interval in either orientation. -/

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

theorem single_edge (b : Bool) :
    (f.charged M.ht).map (fun p =>
      ((observeGrid M 0 b).atTime 0 p,(observeGrid M 0 b).atTime 1 p)) =
       f.marginalLaw ⊗ₘ transition f M.ht := by
  rw [edge_eq]
  cases b
  · simp [sample,stamp,edgeLaw]
  simpa [sample,stamp] using edge_symm f M

theorem predicts_single (b : Bool) :
    Predicts (observeGrid M 0 b) (f.charged M.ht) (transition f M.ht) 0 := by
  intro F hF
  let G := observeGrid M 0 b
  have eq (p : M.Path) : G.seq 0 p = fun _ => G.atTime 0 p := by
    funext k
    rw [seq_value,Nat.zero_sub]
  let H := fun x : ℝ × ℝ => F ((fun _ => x.1),x.2)
  have m : Measurable H := hF.comp ((measurable_pi_lambda _ fun _ => measurable_fst).prodMk
    measurable_snd)
  have hu := m.lintegral_kernel_prod_right' (κ := transition f M.ht)
  have h : (∫⁻ x, H x ∂(f.charged M.ht).map (fun p => (G.atTime 0 p,G.atTime 1 p))) =
      (∫⁻ x, ∫⁻ y, H (x,y) ∂transition f M.ht x ∂(f.charged M.ht).map (G.atTime 0)) := by
    dsimp only [G]
    rw [single_edge,sample_marginal _ _ _ _ (Nat.zero_le _),Measure.lintegral_compProd m]
  rw [lintegral_map m ((G.at_m 0).prodMk (G.at_m 1)),lintegral_map hu (G.at_m 0)] at h
  simp_rw [show ∀ p, (observeGrid M 0 b).seq 0 p = _ from eq]
  exact h

end UV.MovingChargedDepth.Maximal
