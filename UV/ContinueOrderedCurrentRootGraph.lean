import UV.ContinueOrderedCurrentRootTrace
import UV.ContinueOrderedCurrentRootLines
import UV.ContinueWilsonJointTraces

/-! The rooted Fourier words at fixed electric order can be integrated
jointly over the interpolation parameters, the dressed charged loops,
and the independent four-momenta of the Maxwell graph. -/

noncomputable section

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {E C ι S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

def rootedPhotonProduct (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    {v : ℝ} (c : GradedGaugeCutoff v) (a : ℝ) (b : Fin n → OSFourSpace)
    (q : B.Chord → OSFourSpace) : ℂ := (∏ e, (line e).value c a (B.flow b q e) : ℝ)

theorem rooted_photon_product (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    {v a : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a) (b : Fin n → OSFourSpace) :
    Measurable (rootedPhotonProduct B line c a b) ∧
    Integrable (rootedPhotonProduct B line c a b) (Measure.pi fun _ : B.Chord => volume) := by
  have hm : Measurable (rootedPhotonProduct B line c a b) :=
    Complex.continuous_ofReal.measurable.comp (measurable_prod _ fun e _ =>
      ((line e).measurable c).comp (B.measurable_flow b e))
  let K := ((1+2*v)+(1+v⁻¹))^2
  refine ⟨hm, ((rooted_routed_integrable B (fun e => (line e).kind) ha b).const_mul
    (K ^ Fintype.card E)).mono' hm.aestronglyMeasurable ?_⟩
  apply ae_of_all
  intro q
  have h := prod_le_prod (s := univ) (fun e _ => abs_nonneg ((line e).value c a (B.flow b q e)))
    (fun e _ => (line e).bound c hv (B.flow b q e))
  simpa only [rootedPhotonProduct,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod,prod_mul_distrib,
    prod_const,card_univ,K,Function.comp_apply] using h

/-- Every loop has a root hopping insertion and its own carrier frequency
and three-momentum. The route and hop interpolation can depend on all
the common parameters and chord momenta. -/
theorem rooted_routed_graph_absolute [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : RootedHopping ι) {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ] (W : C → RootedClosedWord (S × (B.Chord → OSFourSpace)))
    (r : C → S × (B.Chord → OSFourSpace) → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, |r i s| ≤ 1) :
    Integrable (UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
        (fun i s => (W i).value H m (r i s) s))
      ((μ.prod (Measure.pi fun _ : B.Chord => volume)).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))) := by
  have hp := rooted_photon_product B line c hv ha b
  choose M _ hM using fun i => (W i).uniform H hm
  exact (UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    (μ.prod (Measure.pi fun _ : B.Chord => volume)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ)
    (fun i => (W i).measurable H hm (hr i)) (fun i s => (hM i (r i s) (hI i s) s).1)
    M (fun i s => (hM i (r i s) (hI i s) s).2)).1

end UV.SectorPlane
