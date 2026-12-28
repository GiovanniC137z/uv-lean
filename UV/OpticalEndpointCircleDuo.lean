import UV.OpticalEndpointCircleGrids

/-! The pair of conditional measures has the original half-slab marginals. Both retain the constant extension used in the construction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {T : ℝ}

instance double_prob (hT : 0<T) : IsProbabilityMeasure (double hT) := by
  unfold double
  infer_instance

theorem double_left (hT : 0<T) :
    (double hT).map Prod.fst=neutralContinuousRadialLaw hT := by
  rw [double,Measure.map_comp _ _ measurable_fst,←branch_marginal hT]
  apply Measure.bind_congr_right
  filter_upwards with r
  rw [Kernel.map_apply _ measurable_fst,Kernel.prod_apply]
  exact Measure.fst_prod

theorem double_right (hT : 0<T) :
    (double hT).map Prod.snd=neutralContinuousRadialLaw hT := by
  rw [double,Measure.map_comp _ _ measurable_snd,←branch_marginal hT]
  apply Measure.bind_congr_right
  filter_upwards with r
  rw [Kernel.map_apply _ measurable_snd,Kernel.prod_apply]
  exact Measure.snd_prod

abbrev Duo (T : ℝ) := RadialHistory T × RadialHistory T
abbrev Table := NeutralGrid × NeutralGrid
def scans (d : ℕ→ℝ) (q : Duo T) : Table := (q.1.val ∘ d,q.2.val ∘ d)
def safe (d : ℕ→ℝ) (q : Duo T) : Prop :=
  (∀ i, q.1.val (cap T (d i))=q.1.val (d i)) ∧ (∀ i, q.2.val (cap T (d i))=q.2.val (d i))

theorem double_safe (hT : 0<T) (d : ℕ→ℝ) : ∀ᵐ q ∂double hT,safe d q := by
  have m : ∀ᵐ p ∂neutralContinuousRadialLaw hT,∀ i,p.val (cap T (d i))=p.val (d i) :=
    ae_all_iff.mpr fun _=>full hT _
  have a := m
  rw [←double_left hT] at a
  rw [←double_right hT] at m
  exact (ae_of_ae_map measurable_fst.aemeasurable a).and (ae_of_ae_map measurable_snd.aemeasurable m)

theorem pair_safe (hT : 0<T) (d : ℕ→ℝ) :
    ∀ᵐ q ∂(neutralContinuousRadialLaw hT).map (pair hT),safe d q := by
  have m : MeasurableSet {q : Duo (T/2) | safe d q} := by
    simp only [safe,setOf_and,setOf_forall]
    exact (MeasurableSet.iInter fun _=>measurableSet_eq_fun ((observe _).comp measurable_fst)
      ((observe _).comp measurable_fst)).inter (MeasurableSet.iInter fun _=>
        measurableSet_eq_fun ((observe _).comp measurable_snd) ((observe _).comp measurable_snd))
  rw [ae_map_iff (pair_m hT).aemeasurable m]
  exact ae_of_all _ fun p=>⟨fun _=>portion_full hT false p _,fun _=>portion_full hT true p _⟩

end RadialCut

end UV.OpticalMoment
