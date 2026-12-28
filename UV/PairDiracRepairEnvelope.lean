import UV.PairDiracRepairAbsolute
import Mathlib.MeasureTheory.Integral.Pi

/-! A joint absolute estimate with a specified residual photon envelope. Products keep all variables in their own spaces. No use of cancellation between different terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {p q : X → ℝ} {A B : X → Y → ℂ} {F : X → Z → ℂ}

structure Estimate (μ : Measure Y) (A : X → Y → ℂ) (p : X → ℝ) : Prop where
  meas : Measurable (fun z : X × Y => A z.1 z.2)
  pos : ∀ x,0≤p x
  bound : ∃ C : ℝ,0≤C ∧ ∀ x,Absolute μ (A x) (C*p x)

theorem Estimate.same (h : Estimate μ A p) (e : ∀ x,p x=q x) : Estimate μ A q :=
  funext e ▸ h

theorem Estimate.plus (h : Estimate μ A p) (k : Estimate μ B p) :
    Estimate μ (fun x y => A x y + B x y) p := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨h.meas.add k.meas,h.pos,C+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (h₁ x).plus (h₂ x)

theorem Estimate.mult [SFinite μ] [SFinite ν]
    (h : Estimate μ A p) (k : Estimate ν F q) :
    Estimate (μ.prod ν) (fun x z => A x z.1 * F x z.2) (fun x => p x*q x) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨(h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (k.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
    fun x => mul_nonneg (h.pos x) (k.pos x),C*D,by positivity,fun x => ?_⟩
  rw [mul_mul_mul_comm C D]
  exact (h₁ x).times (h₂ x)

theorem Estimate.factor (h : Estimate μ A p) {b : X → ℂ} (hm : Measurable b)
    (hq : ∀ x,0≤q x) {D : ℝ} (hd : 0≤D) (hb : ∀ x,‖b x‖ ≤ D*q x) :
    Estimate μ (fun x y => b x*A x y) (fun x => q x*p x) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  refine ⟨(hm.comp measurable_fst).mul h.meas,
    fun x => mul_nonneg (hq x) (h.pos x),D*C,by positivity,fun x => ?_⟩
  rw [mul_mul_mul_comm D C]
  exact ((h₁ x).scale (b x)).weaken
    (mul_le_mul_of_nonneg_right (hb x) (mul_nonneg hc (h.pos x)))

theorem Estimate.scale (h : Estimate μ A p) (b : ℂ) :
    Estimate μ (fun x y => b*A x y) p := by
  simpa only [one_mul] using h.factor (b:=fun _ => b) (q:=fun _ => 1) measurable_const
    (fun _ => zero_le_one) (norm_nonneg b) (fun _ => (mul_one ‖b‖).symm.le)

theorem Estimate.unit (X : Type) [MeasurableSpace X] :
    Estimate (Measure.dirac ()) (fun (_ : X) (_ : Unit) => (1:ℂ)) (fun _ => 1) := by
  refine ⟨measurable_const,fun _ => zero_le_one,1,zero_le_one,fun _ => ?_⟩
  exact ⟨integrable_const _,by simp⟩

end UV.FixedShell
