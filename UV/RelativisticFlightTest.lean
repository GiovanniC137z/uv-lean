import UV.RelativisticFlightHistory
import UV.RelativisticFlightDispersion

/-! Fourier response of one labelled bin for a bounded vector test in carrier time. Odd parts cancel inside a symmetric draw, before the infinite-intensity limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def response (Q:ℝ→S) (e:Event):=cis ⟪shift e.1,Q e.2.1⟫
def drag (Q:ℝ→S) (u:ℝ × ℝ):=loss ‖Q u.2‖ u.1
def impulse (Q:ℝ→S) (j:Slot) (w:Track):=⟪jump j w,Q (time j w)⟫

variable {Q:ℝ→S} {R:ℝ}
theorem dot_m {Y:Type} [MeasurableSpace Y] {a b:Y→S} (am:Measurable a) (bm:Measurable b):
    Measurable (fun y=>⟪a y,b y⟫):=
  (am.stronglyMeasurable.inner (𝕜:=ℝ) bm.stronglyMeasurable).measurable

theorem response_m (q:Measurable Q):Measurable (response Q):=
  cis_ct.measurable.comp (dot_m (shift_m.comp measurable_fst) (q.comp measurable_snd.fst))
theorem impulse_m (q:Measurable Q) (j:Slot):Measurable (impulse Q j):=
  dot_m (jump_m j) (q.comp (time_m j))
theorem wave_int {Y:Type} [MeasurableSpace Y] {μ:Measure Y} [IsFiniteMeasure μ] {f:Y→ℝ}
    (h:Measurable f):Integrable (fun y=>cis (f y)) μ:=
  (integrable_const (1:ℝ)).mono' (cis_ct.measurable.comp h).aestronglyMeasurable
    (.of_forall fun _=>(cis_norm _).le)
theorem response_i {μ:Measure Event} [IsFiniteMeasure μ] (q:Measurable Q):
    Integrable (response Q) μ:=
  (integrable_const (1:ℝ)).mono' (response_m q).aestronglyMeasurable
    (.of_forall fun _=>(cis_norm _).le)

theorem drag_m (q:Measurable Q):Measurable (drag Q):=by unfold drag loss survival;fun_prop
theorem drag_b (b:∀ t,‖Q t‖≤R) (u:ℝ × ℝ):‖drag Q u‖≤R^2*(1/u.1^2):=by
  rw [drag,Real.norm_of_nonneg (loss_nn ..)]
  apply (loss_sq ..).trans
  rw [div_pow,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b _) _) (by positivity)
theorem drag_i (hm:0<m) (T:ℝ) (q:Measurable Q) (b:∀ t,‖Q t‖≤R):
    Integrable (drag Q) ((speeds m).prod (slab T)):=
  (((inverse_square hm).comp_fst (slab T)).const_mul (R^2)).mono'
    (drag_m q).aestronglyMeasurable (.of_forall (drag_b b))

theorem bin_response (m T:ℝ) (s:ℕ) (q:Measurable Q):
    (∫ e,response Q e-1 ∂bins m T s)=
    -((∫ u,drag Q u ∂(rate m s).prod (slab T):ℝ):ℂ):=by
  have di:Integrable (drag Q) ((rate m s).prod (slab T)):=
    (integrable_const (1:ℝ)).mono' (drag_m q).aestronglyMeasurable
      (.of_forall fun u=>by rw [drag,Real.norm_of_nonneg (loss_nn ..)];exact loss_le ..)
  have i1:Integrable (fun e=>response Q e-1) (bins m T s):=(response_i q).sub (integrable_const _)
  rw [integral_prod_symm _ i1,integral_prod_symm _ di]
  have e (a:ℝ × ℝ):
      (∫ x:Leap,response Q (x,a)-1 ∂(rate m s).prod heat)=
      -((∫ v,drag Q (v,a.1) ∂rate m s:ℝ):ℂ):=by
    have i:Integrable (fun x:Leap=>response Q (x,a)-1) ((rate m s).prod heat):=
      (wave_int (dot_m shift_m (measurable_const (a:=Q a.1)))).sub (integrable_const _)
    rw [integral_prod _ i]
    change (∫ v,∫ z,twoBandDisplacementWave (Q a.1) (shift (v,z))-1 ∂heat ∂rate m s)=_
    simp_rw [symbol,integral_neg,integral_complex_ofReal];rfl
  simp_rw [e]
  rw [integral_fun_fst (fun t=> -((∫ v,drag Q (v,t) ∂rate m s:ℝ):ℂ)),show visits.real univ=1 by simp,one_smul,
    integral_neg,integral_complex_ofReal]


end UV.Flight
