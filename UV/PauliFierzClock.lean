import UV.PauliFierzProducts

/-! Normalized insertion coordinates. Closed subintervals of arbitrarily short duration share the same probability measure and the same majorants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

def clock (s:ℝ):=max 0 (min 1 s)
def elapsed (t s:ℝ):=t*clock s
def left (t s:ℝ):=t-elapsed t s
abbrev unit : Measure ℝ:=volume.restrict (Ioc 0 1)

instance unit_prob:IsProbabilityMeasure unit:=by
  constructor
  simp [unit]

theorem elapsed_of {s:ℝ} (h:s∈Icc (0:ℝ) 1) (t:ℝ):elapsed t s=t*s:=by
  rw [elapsed,clock,min_eq_right h.2,max_eq_right h.1]

theorem left_of {s:ℝ} (h:s∈Icc (0:ℝ) 1) (t:ℝ):left t s=t-t*s:=by
  rw [left,elapsed_of h]

theorem left_range {t T:ℝ} (h:t∈Icc 0 T) (s:ℝ): left t s∈Icc 0 T:=
  ⟨sub_nonneg.mpr (mul_le_of_le_one_right h.1 (max_le zero_le_one (min_le_left ..))),
   (sub_le_self t (mul_nonneg h.1 (le_max_left ..))).trans h.2⟩

theorem elapsed_m {t s:Ω→ℝ} (m:Measurable t) (d:Measurable s):
    Measurable (fun i=>elapsed (t i) (s i)):=
  m.mul (measurable_const.max (measurable_const.min d))

theorem left_m {t s:Ω→ℝ} (m:Measurable t) (d:Measurable s):
    Measurable (fun i=>left (t i) (s i)):=m.sub (elapsed_m m d)

def Charge.step (B:Charge) (b:Bool) (y:Slot) (t:ℝ) (f:Wave) (s:ℝ):Wave:=
  if b then B.single y (B.free (elapsed t s) f) else B.contact y (B.free (elapsed t s) f)

theorem Family.step (h:Family x F) (B:Charge) (b:Bool) {t:Ω→ℝ} (m:Measurable t):
    Family (fun z:Ω × ℝ=>x z.1)
      (fun z:Ω × ℝ=>B.step b (x z.1) (t z.1) (F z.1) z.2):=by
  have a:Family (fun z:Ω × ℝ=>x z.1)
      (fun z:Ω × ℝ=>B.free (elapsed (t z.1) z.2) (F z.1)):=
    (h.pull measurable_fst).free B (elapsed_m (m.comp measurable_fst) measurable_snd)
  cases b
  · exact a.contact B
  exact a.single B

theorem Family.fixed {y:Slot} {f:Wave} (h:Test f) :
    Family (fun _:Ω=>y) (fun _=>f):=by
  obtain ⟨N,a,C,p,k⟩:=h.2.2
  refine ⟨measurable_const,fun _=>h,h.1.comp measurable_snd,N,a/y.1.val,fun _=>C,
    div_pos p y.1.property,.fixed k.nn,fun _=>?_⟩
  rw [div_mul_cancel₀ _ (show 0<y.1.val from y.1.property).ne']
  exact k

theorem Family.at_index (h:Family x F) (i:Ω) (B:Charge) (b:Bool) (t:ℝ):
    Family (fun _:ℝ=>x i) (B.step b (x i) t (F i)):=by
  have u:=fixed (Ω:=ℝ) (y:=x i) (h.test i)
  have w:=u.free B (elapsed_m (t:=fun _:ℝ=>t) measurable_const measurable_id)
  cases b
  · exact w.contact B
  exact w.single B

end UV.PauliFierz
