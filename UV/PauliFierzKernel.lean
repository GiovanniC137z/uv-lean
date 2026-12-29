import UV.PauliFierzCalculus
import UV.PauliFierzRamps

/-! Continuous bounded tests in inverse energy determine the measurable distribution of physical energies. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {Ω:Type} [MeasurableSpace Ω] [SecondCountableTopology X]
  {R:Ω→X →L[ℂ] X} (sa:∀ i,IsSelfAdjoint (R i))
  (m:∀ z:X,Measurable (fun i=>⟪z,R i z⟫.re))

include m
theorem energy_measurable (d:∀ i,DenseRange (R i)) (f:Ω→X) (u:X)
    (l:∀ i,R i (f i)=u) (w:‖u‖=1):
    Measurable (fun i=>energyLaw (sa i) (f i)):=by
  let μ:=fun i=>(energyLaw (sa i) (f i)).map (Inv.inv:ℝ→ℝ)
  haveI : ∀ i,IsProbabilityMeasure (energyLaw (sa i) (f i)):=fun i=>
    prob (sa i) (f i) (d i) (by rw [l,w])
  haveI : ∀ i,IsProbabilityMeasure (μ i):=fun i=>Measure.isProbabilityMeasure_map
    (μ:=energyLaw (sa i) (f i)) measurable_inv.aemeasurable
  have b:Measurable μ:=by
    apply rays_m
    intro a n
    have q (i): (∫ q,ramp a n q ∂μ i)=⟪u,cfc (ramp a n) (R i) u⟫.re:=by
      have s:=(law_test (sa i) (f i) (d i) (f:=fun E=>ramp a n E⁻¹)
        ((ramp_cont a n).measurable.comp measurable_inv) (ramp_cont a n)
        (fun _ _ _=>by simp)).2
      rw [l] at s
      rw [show μ i=(energyLaw (sa i) (f i)).map Inv.inv from rfl,
        integral_map measurable_inv.aemeasurable (ramp_cont a n).aestronglyMeasurable]
      exact s
    simp_rw [q]
    exact Complex.continuous_re.measurable.comp
      ((stronglyMeasurable_const (b:=u)).inner (𝕜:=ℂ)
        (cfc_sm sa m (ramp_cont a n) u)).measurable
  have he:(fun i=>energyLaw (sa i) (f i))=(fun i=>(μ i).map (Inv.inv:ℝ→ℝ)):=by
    funext i
    unfold μ
    rw [Measure.map_map measurable_inv measurable_inv]
    simp
  rw [he]
  exact (Measure.measurable_map _ measurable_inv).comp b

end UV.PauliFierz.Spectral
