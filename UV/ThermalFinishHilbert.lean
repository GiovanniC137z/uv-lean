import UV.WilsonPhotonProcess
import UV.ContinueOrderedTorusTree
import UV.ContinueOrderedEnvelopeSewing
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A measurable family of Fourier test vectors in the full mixed
counting and Lebesgue space. The real Gaussian field will be applied to
these vectors. Coherent pointwise versions are obtained by indexing the
joint readout by the Hilbert space itself. -/
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace
namespace UV.SectorPlane.Instantaneous

abbrev ModeSpace := Lp ℂ 2 orderedTorusTransferMeasure
abbrev Port := Option (Fin 3)
abbrev Forms := PiLp 2 (fun _ : Port => ModeSpace)

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem mode_space_separable : SecondCountableTopology ModeSpace := by infer_instance

theorem forms_separable : SecondCountableTopology Forms := by infer_instance

theorem to_modes_measurable {Θ : Type} [MeasurableSpace Θ]
    (f : Θ → OrderedTorusTransfer → ℂ) (hm : Measurable (Function.uncurry f))
    (hl : ∀ t, MemLp (f t) 2 orderedTorusTransferMeasure) :
    StronglyMeasurable (fun t => (hl t).toLp (f t)) := by
  letI : MeasurableSpace ModeSpace := borel _
  letI : BorelSpace ModeSpace := ⟨rfl⟩
  let v (t) := (hl t).toLp (f t)
  have hd (a : ModeSpace) : Measurable (fun t => dist (v t) a) := by
    have he (t) : dist (v t) a = Real.sqrt (∫ w, ‖f t w - a w‖^2 ∂orderedTorusTransferMeasure) := by
      rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),←real_inner_self_eq_norm_sq,L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (v t) a,(hl t).coeFn_toLp] with w hw hw'
      rw [hw,Pi.sub_apply,real_inner_self_eq_norm_sq]
      change v t w = _ at hw'
      rw [hw']
    simp_rw [he]
    have hh := (hm.sub ((Lp.stronglyMeasurable a).measurable.comp measurable_snd)).norm.pow_const (2:ℕ)
    exact hh.stronglyMeasurable.integral_prod_right'.measurable.sqrt
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose ε hε hr using fun a : s => Metric.isOpen_iff.mp hs a.val a.property
  let U := fun a : s => Metric.ball a.val (ε a)
  have hU : ⋃ a, U a = s := by
    apply Subset.antisymm (iUnion_subset hr)
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,Metric.mem_ball_self (hε _)⟩
  obtain ⟨I,hI,h⟩ := isOpen_iUnion_countable U (fun _ => Metric.isOpen_ball)
  rw [← hU,← h,preimage_iUnion₂]
  exact MeasurableSet.biUnion hI (fun a _ => measurableSet_lt (hd a.val) measurable_const)

end UV.SectorPlane.Instantaneous
