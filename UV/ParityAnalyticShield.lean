import UV.ParityAnalyticLine

/-! Uniform resolvent domination for nonnegative spectral parameters.
Constants are local in the external complex variable and do not
depend on the upper integration endpoint. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def Guard (z : ℂ) (D : ℝ) := 0<D ∧ ∀ v : ℝ,0<v → 1+v≤D*‖z+v‖
variable {z w : ℂ} {D E : ℝ}

theorem make_guard {c : ℝ} (hc : 0<c) (h : ∀ v : ℝ,0<v → c≤‖z+v‖) :
    ∃ D,Guard z D := by
  refine ⟨(1+‖z‖)/c+1,by positivity,?_⟩
  intro v hv
  have hm : v≤‖z+v‖+‖z‖ := by
    simpa only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] using
      norm_sub_le (z+(v:ℂ)) z
  have ht := mul_le_mul_of_nonneg_left (h v hv) (show 0≤(1+‖z‖)/c by positivity)
  rw [div_mul_cancel₀ _ hc.ne'] at ht
  linarith

theorem guard_upper (hz : 0<z.im) : ∃ D,Guard z D := by
  apply make_guard hz
  intro v _
  simpa using (Complex.im_le_norm (z+(v:ℂ)))

theorem guard_real {x : ℝ} (hx : 0<x) : ∃ D,Guard x D := by
  apply make_guard hx
  intro v hv
  exact (show x≤((x:ℂ)+(v:ℂ)).re by simp [hv.le]).trans (Complex.re_le_norm _)

theorem Guard.nonzero (h : Guard z D) {v : ℝ} (hv : 0<v) : z+v≠0 := by
  intro he
  have ht := h.2 v hv
  rw [he,norm_zero,mul_zero] at ht
  linarith

theorem Guard.near (h : Guard z D) : ∀ᶠ w in 𝓝 z,Guard w (2*D) := by
  have hd := h.1
  have hc : ContinuousAt (fun w => D*‖z-w‖) z := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (by simp : D*‖z-z‖<1/2))] with w hw
  refine ⟨by positivity,fun v hv => ?_⟩
  have hs : ‖z+v‖≤‖z-w‖+‖w+v‖ := by
    simpa only [←add_assoc,sub_add_cancel] using norm_add_le (z-w) (w+(v:ℂ))
  linarith [mul_le_mul_of_nonneg_left hs hd.le,h.2 v hv]

theorem pair_guard (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    ‖(z+v)⁻¹*(w+v)⁻¹‖ ≤ cauchy v*(D*E) := by
  rw [norm_mul,norm_inv,norm_inv,cauchy]
  have hd := hz.1
  have he := hw.1
  have hh : 1+v^2≤(D*‖z+v‖)*(E*‖w+v‖) :=
    (show 1+v^2≤(1+v)*(1+v) by nlinarith).trans
      (mul_le_mul (hz.2 _ hv) (hw.2 _ hv) (by positivity) (by positivity))
  have ht := norm_pos_iff.mpr (hz.nonzero hv)
  have hu := norm_pos_iff.mpr (hw.nonzero hv)
  field_simp
  linarith

def pair (b : ℝ → ℝ) (z w : ℂ) (v : ℝ) :=
  (b v:ℂ)*((z+v)⁻¹*(w+v)⁻¹)
def resolvent (b : ℝ → ℝ) (z w : ℂ) (v : ℝ) :=
  (b v:ℂ)*((z+v)⁻¹-(w+v)⁻¹)

theorem resolvent_pair (b : ℝ → ℝ) (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    resolvent b z w v=(w-z)*pair b z w v := by
  have h := hz.nonzero hv
  have k := hw.nonzero hv
  unfold resolvent pair
  field_simp
  ring

variable {b : ℝ → ℝ} {M : ℝ} (hb : Measurable b) (hM : ∀ v,|b v|≤M)

include hM in
theorem pair_bound (hz : Guard z D) (hw : Guard w E) {v : ℝ} (hv : 0<v) :
    ‖pair b z w v‖≤cauchy v*(M*(D*E)) := by
  rw [pair,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (hM v) (pair_guard hz hw hv) (norm_nonneg _)
    ((abs_nonneg _).trans (hM v))).trans_eq (by ring)

include hb hM

theorem pair_int (hz : Guard z D) (hw : Guard w E) :
    IntegrableOn (pair b z w) (Ioi 0) := by
  apply (cauchy_int.mul_const (M*(D*E))).integrableOn.mono'
  · exact (show Measurable (pair b z w) by unfold pair;fun_prop).aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hv => pair_bound hM hz hw hv

theorem resolvent_int (hz : Guard z D) (hw : Guard w E) :
    IntegrableOn (resolvent b z w) (Ioi 0) :=
  ((pair_int hb hM hz hw).const_mul (w-z)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv => (resolvent_pair b hz hw hv).symm)

end UV.ParityFinish
