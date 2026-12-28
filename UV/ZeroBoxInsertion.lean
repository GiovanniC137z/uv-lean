import UV.ZeroBoxTemporal
import UV.ZeroBoxSpatial

/-! A complete insertion includes every position. At the source level these are finite superpositions and integrals of ordered words. Only this algebraic description enters the zero-mode argument. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
local notation "Mat" => Matrix ι ι ℂ


inductive Probe
  | constant
  | scalar (ν : ℝ)

inductive Insertions (H : RootedHopping ι) (m : ℝ) :
    Probe → (RootMomentum → ℂ) → Prop
  | spatial (r : ℝ) (hr : |r|≤1) (i : Fin 3) (w : Cycle) :
      Insertions H m .constant (fun x => (vectorInsert H (axis i) m r w.pieces x).trace)
  | temporal (r : ℝ) (hr : |r|≤1) (ν : ℝ) (w : Cycle) :
      Insertions H m (.scalar ν) (fun x => (scalarInsert H m r ν w.pieces x).trace)
  | zero (p : Probe) : Insertions H m p (fun _ => 0)
  | scale {p f} (a : ℂ) : Insertions H m p f → Insertions H m p (fun x => a*f x)
  | add {p f g} : Insertions H m p f → Insertions H m p g →
      Insertions H m p (fun x => f x+g x)
  | average {T : Type} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
      {p} (f : T → RootMomentum → ℂ)
      (hi : Integrable (fun z : T × RootMomentum => f z.1 z.2) (μ.prod volume))
      (h : ∀ t, Insertions H m p (f t)) :
      Insertions H m p (fun x => ∫ t,f t x ∂μ)

def Probe.regular : Probe → Prop
  | .constant => True
  | .scalar ν => ν≠0

variable [Nonempty ι]

include hm in
theorem integrated_zero {p : Probe} (hp : p.regular) {f : RootMomentum → ℂ}
    (hf : Insertions H m p f) : Integrable f ∧ (∫ x,f x)=0 := by
  induction hf with
  | spatial r hr i w => exact spatial_cancellation H hm r hr i w
  | temporal r hr ν w => exact temporal_cancellation H hm r ν hr hp w
  | zero => simp
  | scale a _ ih =>
    obtain ⟨hi,hz⟩ := ih hp
    exact ⟨hi.const_mul _,by rw [integral_const_mul,hz,mul_zero]⟩
  | add _ _ h k =>
    obtain ⟨hi,he⟩ := h hp
    obtain ⟨hj,hf⟩ := k hp
    exact ⟨hi.add hj,by rw [integral_add hi hj,he,hf,add_zero]⟩
  | average μ f hi _ ih =>
    refine ⟨hi.integral_prod_right,?_⟩
    rw [integral_integral_swap (f:=fun x s => f s x) hi.swap]
    exact integral_eq_zero_of_ae (ae_of_all _ fun t => (ih t hp).2)

end UV.BoxLimit