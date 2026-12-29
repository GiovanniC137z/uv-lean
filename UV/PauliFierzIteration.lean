import UV.PauliFierzClock

/-! Integration of each time parameter is over a fixed probability interval. The second interaction uses the quadratic contact and consumes two powers of the charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

abbrev Amplitude := ℝ → Wave → ℝ

def Charge.part (B:Charge) (y:Slot) (b:Bool) (A:Amplitude) (t:ℝ) (f:Wave) (s:ℝ):=
  A (left t s) (B.step b y t f s)
def Charge.insert (B:Charge) (y:Slot) (b:Bool) (A:Amplitude) (t:ℝ) (f:Wave):=
  t*∫ s,B.part y b A t f s ∂unit

theorem single_family {f:Wave} (h:Test f) (B:Charge) (b:Bool) (y:Slot) (t:ℝ):
    Family (fun _:ℝ=>y) (B.step b y t f):=
  (Family.fixed (Ω:=Unit) (y:=y) h).at_index () B b t

theorem absolute {g:ℝ→ℝ} {c:ℝ} (m:Measurable g) (h:∀ s,|g s|≤c):
    Integrable g unit := (integrable_const c).mono' m.aestronglyMeasurable (.of_forall h)

theorem abs_integral {g:ℝ→ℝ} {c:ℝ} (h:∀ s,|g s|≤c): |∫ s,g s ∂unit|≤c:=by
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one,one_mul] using
    (norm_integral_le_of_norm_le_const (μ:=unit) (f:=g) (.of_forall h))

theorem Charge.exact_int (B:Charge) (y:Slot) (e:ℝ) (b:Bool) (t:ℝ) {f:Wave} (h:Test f):
    Integrable (B.part y b (B.entry y e) t f) unit:=by
  have a:=single_family h B b y t
  obtain ⟨C,_,w⟩:=a.norm_bound
  exact absolute (c:=C y) (a.entry B e (left_m measurable_const measurable_id))
    (fun s=>(B.entry_le y e _ (a.test s)).trans (w s))

theorem Family.entry_bound (h:Family x F) (B:Charge): ∃ C:Slot→ℝ,Paid C ∧
    ∀ e t i,|B.entry (x i) e t (F i)|≤C (x i):=by
  obtain ⟨C,k,b⟩:=h.norm_bound
  exact ⟨C,k,fun e t i=>(B.entry_le _ _ _ (h.test i)).trans (b i)⟩

end UV.PauliFierz
