import UV.MovingSeamMaxHistory

/-! The transition kernel is disintegrated from the two endpoints of the original, normalized charged path measure. -/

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

def transition (ht : 0 < T) : Kernel ℝ ℝ :=
  condDistrib (fun p : RadialHistory T => p.val T) (fun p => p.val 0) (f.charged ht)

instance transition_prob (ht : 0 < T) : IsMarkovKernel (transition f ht) := by
  unfold transition
  infer_instance

def edgeLaw (ht : 0 < T) : Measure (ℝ × ℝ) :=
  (f.charged ht).map (fun p => (p.val 0,p.val T))

instance edge_prob (ht : 0 < T) : IsProbabilityMeasure (edgeLaw f ht) :=
  Measure.isProbabilityMeasure_map (((observe _).prodMk (observe _)).aemeasurable)

theorem edge_eq : f.marginalLaw ⊗ₘ transition f M.ht = edgeLaw f M.ht := by
  rw [← M.at_zero f]
  exact compProd_map_condDistrib (observe _).aemeasurable

theorem oriented_arms (b : Bool) :
    (f.charged M.ht).map (fun p => (M.cut b p,M.cut (!b) p)) =
      (double M.half.ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2) := by
  cases b
  · exact M.paired_ground f
  · exact (M.ground_reversible f).trans (M.paired_ground f)

theorem edge_symm : (f.charged M.ht).map (fun p => (p.val M.T,p.val 0)) =
    edgeLaw f M.ht := by
  let F := fun q : Duo M.half.T => (q.1.val 0,q.2.val 0)
  have hm : Measurable F := ((observe 0).comp measurable_fst).prodMk
    ((observe 0).comp measurable_snd)
  have he := congrArg (fun μ => μ.map F) (M.ground_reversible f)
  have ht : (0:ℝ) ∈ Icc 0 M.half.T := left_mem_Icc.mpr M.half.ht.le
  dsimp only at he
  rw [Measure.map_map hm ((M.cut_m true).prodMk (M.cut_m false)),
    Measure.map_map hm ((M.cut_m false).prodMk (M.cut_m true))] at he
  simpa [Function.comp_def,F,M.cut_val _ _ ht,edgeLaw] using he

end UV.MovingChargedDepth.Maximal
