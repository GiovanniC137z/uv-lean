import UV.PauliFierzDomain
import UV.PauliFierzWeak
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The countably generated configuration space gives second countability of bosonic Fock space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

scoped instance config_cg : MeasurableSpace.CountablyGenerated Config :=
  MeasurableSpace.CountablyGenerated.comap code

set_option synthInstance.maxHeartbeats 170000 in
theorem fock_second : SecondCountableTopology Fock := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤):=⟨by norm_num⟩
  letI : MeasureTheory.IsSeparable fock:=by infer_instance
  letI : SecondCountableTopology Ambient:=by infer_instance
  exact TopologicalSpace.secondCountableTopology_induced Fock Ambient Subtype.val

variable {Ω:Type} [MeasurableSpace Ω]
theorem strong_ket {F:Ω→Wave} (h:∀ i, Test (F i)) (m:Measurable (Function.uncurry F)):
    StronglyMeasurable (fun i=>embed (h i).ket):=by
  letI:=fock_second
  apply Spectral.weak_strong
  intro z
  have b:Measurable (fun p:Ω × Config=>z.val p.2*conj (F p.1 p.2)):=
    ((Lp.stronglyMeasurable z.val).measurable.comp measurable_snd).mul
      (Complex.continuous_conj.measurable.comp m)
  have q (i):⟪embed (h i).ket,z⟫=∫ y,z.val y*conj (F i y) ∂fock:=by
    change ⟪vec (F i),z.val⟫=_
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h i).rep] with y hy
    rw [hy,RCLike.inner_apply]
  simp_rw [q]
  exact Complex.continuous_re.measurable.comp b.stronglyMeasurable.integral_prod_right'.measurable

end UV.PauliFierz
