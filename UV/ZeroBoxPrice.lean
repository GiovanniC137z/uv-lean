import UV.ZeroBoxDivide
import UV.ZeroBoxApprox

/-! A single choice of quadrature order covers the entire graph. On unrounded parameters the normalized proxy has a global bound and the right limit away from spatial harmonic modes. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {F : ℝ → Z → ℂ} {f : Z → ℂ} {q : Z → E → V}

def normalized (q : Z → E → V) (F : ℝ → Z → ℂ) (d : ℝ) (x : Z) :=
  pay (2*Fintype.card E+1) d (gains G L (q x)) (F d x)

def normalizedLimit (q : Z → E → V) (f : Z → ℂ) (x : Z) :=
  f x/(gains G L (q x):ℂ)

structure Estimates (G : CTPacketGraph E n) (L : E → CTPhoton) (q : Z → E → V)
    (F : ℝ → Z → ℂ) (f : Z → ℂ) : Prop where
  close : Corrects F f
  measurable : ∀ d,0<d → d≤1 → Measurable (F d)
  target : Measurable f
  soft : ∃ A : ℝ,0≤A ∧ ∀ z, ‖f z‖ ≤ A * gains G L (q z)
  regular : ∀ z,(∀ i,point (q z i)≠0) → ContinuousAt f z

variable {G L} (h : Estimates G L q F f)

include h
omit [DecidableEq E] in
theorem Estimates.bounded :
    ∃ A : ℝ,0≤A ∧ ∀ d,0<d → d≤1 → ∀ z,‖normalized G L q F d z‖≤A := by
  obtain ⟨A,hA,hb⟩ := h.soft
  obtain ⟨C,hC,hc⟩ := h.close.2 (2*Fintype.card E+1+1)
  exact ⟨A+C,by positivity,fun d hd hs z => pay_bound hd hs hA hC (hb z) (hc d hd hs z)⟩

omit [DecidableEq E] in
theorem Estimates.normal_meas (hq : Measurable q) {d : ℝ} (hd : 0<d) (hs : d≤1) :
    Measurable (normalized G L q F d) :=
  pay_meas ((gains_cont G L).measurable.comp hq) (h.measurable d hd hs)

omit [DecidableEq E] in
theorem Estimates.target_meas (hq : Measurable q) :
    Measurable (normalizedLimit G L q f) :=
  h.target.div (Complex.continuous_ofReal.measurable.comp ((gains_cont G L).measurable.comp hq))

omit [DecidableEq E] in
theorem Estimates.normal_limit {d : ℕ → ℝ} (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1)
    (ht : Tendsto d atTop (𝓝 0)) {x : ℕ → Z} {z : Z} (hz : Tendsto x atTop (𝓝 z))
    (hq : ContinuousAt q z) (hn : ∀ i,point (q z i) ≠ 0) :
    Tendsto (fun i => normalized G L q F (d i) (x i)) atTop
      (𝓝 (normalizedLimit G L q f z)) :=
  pay_limit (Nat.succ_ne_zero _) ht
    (((gains_cont G L).tendsto _).comp (hq.tendsto.comp hz))
    (gains_pos G L hn) (h.close.limit hd hs ht x ((h.regular z hn).tendsto.comp hz))

end UV.BoxLimit