import UV.PauliFierzLimits
import Mathlib.Topology.Compactness.Lindelof

/-! Weak-to-strong measurability in the separable Hilbert space. The real parts of the matrix coefficients already suffice. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
open TopologicalSpace
variable {Ω:Type} [MeasurableSpace Ω]

theorem score {ι:Type} {g:ι→X} (d:DenseRange g) (v:X) (c:ℝ):
    c<‖v‖^2 ↔ ∃ i,c<2*⟪v,g i⟫.re-‖g i‖^2:=by
  have h (y:X):‖v-y‖^2=‖v‖^2-2*⟪v,y⟫.re+‖y‖^2:=norm_sub_sq (𝕜:=ℂ) _ _
  constructor
  · intro b
    obtain ⟨i,hi⟩:=d.exists_dist_lt v (sqrt_pos_of_pos (sub_pos.mpr b))
    rw [dist_eq_norm] at hi
    exact ⟨i,by nlinarith [h (g i),sq_sqrt (sub_pos.mpr b).le,norm_nonneg (v-g i)]⟩
  · rintro ⟨i,hi⟩
    nlinarith [h (g i),sq_nonneg ‖v-g i‖]

variable [SecondCountableTopology X]

theorem weak_norm {F:Ω→X} (m:∀ y:X, Measurable (fun i=>⟪F i,y⟫.re)):
    Measurable (fun i=>‖F i‖):=by
  have h:Measurable (fun i=>‖F i‖^2):=by
    apply measurable_of_Ioi
    intro c
    rw [show (fun i=>‖F i‖^2) ⁻¹' Ioi c=
      ⋃ n,{i|c<2*⟪F i,denseSeq X n⟫.re-‖denseSeq X n‖^2} from by
        ext i;rw [mem_iUnion];exact score (denseRange_denseSeq X) _ _]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const
      ((measurable_const.mul (m _)).sub measurable_const)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

theorem weak_strong {F:Ω→X} (m:∀ y:X, Measurable (fun i=>⟪F i,y⟫.re)):
    StronglyMeasurable F:=by
  letI : MeasurableSpace X:=borel X
  letI : BorelSpace X:=⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r pos sub using fun x:s=>Metric.isOpen_iff.mp hs x.val x.property
  let U:=fun x:s=>Metric.ball (x:X) (r x)
  obtain ⟨k,hk,b⟩:=(HereditarilyLindelof_LindelofSets s).elim_countable_subcover U
    (fun _=>Metric.isOpen_ball) (fun x hx=>mem_iUnion.mpr
      ⟨⟨x,hx⟩,Metric.mem_ball_self (pos _)⟩)
  have e:s=⋃ x ∈ k,U x:=le_antisymm b (iUnion₂_subset fun x _=>sub x)
  rw [e,preimage_iUnion]
  simp_rw [preimage_iUnion]
  apply MeasurableSet.biUnion hk
  intro x _
  have t:=weak_norm (F:=fun i=>F i-x.val) (by
    intro y
    simp only [inner_sub_left,Complex.sub_re]
    exact (m y).sub_const _)
  simpa only [preimage, U,Metric.mem_ball,dist_eq_norm] using measurableSet_lt t
    (measurable_const (a:=r x))

end UV.PauliFierz.Spectral
