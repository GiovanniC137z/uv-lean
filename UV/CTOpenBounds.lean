import UV.CTOpenMeasurable
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

attribute [local instance] rootedSlotMeasurable rootedSlotBorel

variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ}
namespace CTShift
variable (U : CTShift H m r P K)
set_option maxHeartbeats 460000 in
theorem open_bound [Nonempty ι] (hm : 0<m) (hr : Measurable r)
    {a : Q → P → ℂ} (ha : ∀ vs, CTBound (fun q => ctJet vs (a q) 0))
    {x : Q → RootMomentum} (hx : Measurable x) (w : CTVariation P) (i j : K) :
    CTBound (fun q => U.openRoute (a q) q (x q) w i j) := by
  have greenB (l : K) : CTBound (fun q => U.green l q (x q)) := by
    have harg : Measurable (fun q => (r q,x q+U.shift l q)) := hr.prodMk (hx.add (U.measurable l))
    have hc : Measurable (fun z : ℝ × RootMomentum => H.inverse m z.1 z.2) :=
      (H.inverse_continuous hm).measurable
    unfold green
    refine ⟨?_,m⁻¹,fun q => ?_⟩
    · simpa only [Function.comp_def] using hc.comp harg
    exact (((H.data (x q + U.shift l q).2).scale (r q)).resolvent_bound hm (x q + U.shift l q).1).trans (twoBand_resolvent_bound hm 0 _).2
  induction w generalizing i with
  | root vs => exact (greenB i).mul ((ha vs).smul (.const _))
  | neg b hb => exact (hb i).neg
  | add b c hb hc => exact (hb i).add (hc i)
  | insert v vs b hb =>
    simp only [openRoute]
    exact CTBound.sum _ (F:=fun k q => U.green i q (x q) *
      ctJet (v::vs) (U.D i k q (x q)) 0 * U.openRoute (a q) q (x q) b k j)
      fun k => ((greenB i).mul (open_vertex (U.contact v vs i k) hx)).mul (hb k)

local notation "Slot" => EuclideanSpace ℂ ι

def openAmplitude (a : Q → P → ℂ) (x : Q → RootMomentum)
    (us : List P) (i j : K) (b c : Q → UnitVector Slot) (q : Q) : ℂ :=
  ⟪(b q).val,Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) (U.openRoute (a q) q (x q) (.mixed us) i j) (c q).val⟫

/-- The normalized external slot vectors may depend measurably on
the joint photon transfers, including their transverse polarizations. -/
theorem open_amplitude [Nonempty ι] (hm : 0<m) (hr : Measurable r)
    {a : Q → P → ℂ} (ha : ∀ vs, CTBound (fun q => ctJet vs (a q) 0))
    {x : Q → RootMomentum} (hx : Measurable x) (us : List P) (i j : K)
    (b c : Q → UnitVector Slot) (hb : Measurable (fun q => (b q).val)) (hc : Measurable (fun q => (c q).val)) :
    Measurable (U.openAmplitude a x us i j b c) ∧
      ∃ B : ℝ, ∀ q, ‖U.openAmplitude a x us i j b c q‖ ≤ B := by
  obtain ⟨h,C,bd⟩ := U.open_bound hm hr ha hx (.mixed us) i j
  have hOp : Continuous (fun A : Mat => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) A) :=
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv).continuous
  have act : Continuous (fun v : (Slot →L[ℂ] Slot) × Slot => v.1 v.2) := by fun_prop
  refine ⟨continuous_inner.measurable.comp (hb.prodMk (act.measurable.comp ((hOp.measurable.comp h).prodMk hc))),
    C,fun q => ?_⟩
  unfold openAmplitude
  apply (norm_inner_le_norm _ _).trans
  rw [(b q).property,one_mul]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [(c q).property,mul_one]
  exact bd q

end CTShift
end UV.SectorPlane
