import UV.OpticalEndpointCircleDominate

/-! The full vacuum matrix element is real and nonnegative on the diagonal. A zero forces all matrix elements of the first half transfer from that input to vanish. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ) (N : ℕ)
def pairing (v w : State) := ∫ q,M.amplitude l N v w q ∂M.geometry

theorem vacuum_comparison (v : State) :
    Integrable (M.reflected (M.half.halfAmp l N v)) M.geometry ∧
    (∫ q,M.reflected (M.half.halfAmp l N v) q ∂M.geometry).re≤(M.pairing l N v v).re ∧
    (M.pairing l N v v).im=0 := by
  obtain ⟨hi,hj,ht⟩:=M.limit_integral v (M.cutTerm_m l N v)
    (M.reflected_m (M.half.halfAmp_m l N v)) (M.cutTerm_bound l N v) (M.cutTerm_lim l N v)
  obtain ⟨_,_,hu⟩:=M.limit_integral v (M.wholeTerm_m l N v)
    (M.amplitude_m l N v v) (M.wholeTerm_bound l N v) (M.wholeTerm_lim l N v)
  have b (s : Finset Site) :=
    (M.finite_reflection l (copies s N) _ (M.half.entrance_m v) (hi s)).2
  refine ⟨hj,?_,?_⟩
  · exact le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
      (Complex.continuous_re.continuousAt.tendsto.comp hu) (.of_forall fun s=>(b s).1)
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu)
      (tendsto_const_nhds.congr fun s=>(b s).2.symm)

theorem diagonal_nn (v : State) : 0≤(M.pairing l N v v).re :=
  (M.reflected_positive (M.half.halfAmp_m l N v) (M.vacuum_comparison l N v).1).1.trans
    (M.vacuum_comparison l N v).2.1

theorem halve_null {v : State} (h : (M.pairing l N v v).re=0) (w : State) :
    M.half.pairing l N v w=0 := by
  obtain ⟨i,j,_⟩:=M.vacuum_comparison l N v
  have m:=M.half.halfAmp_m l N v
  have a := (M.reflected_positive m i).1
  have b := M.null_center m i (le_antisymm (j.trans_eq h) a)
  obtain ⟨_,_,c⟩:=M.half.amplitude_bound l N
  exact M.half.null_pairing m b (state_m w) (c v w).1

theorem first_law :
    M.geometry.map (M.segment false)=M.half.geometry := by
  have e : (M.geometry.map M.twin).map Prod.fst=M.half.outward ∘ₘ stationary := by
    rw [M.twin_law,Measure.map_comp _ _ measurable_fst]
    apply Measure.bind_congr_right
    filter_upwards with a
    rw [Kernel.map_apply _ measurable_fst,Kernel.prod_apply]
    exact Measure.fst_prod
  rw [Measure.map_map measurable_fst M.twin_m,M.half.release] at e
  exact e

end Model

end UV.OpticalMoment
