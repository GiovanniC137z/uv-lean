import UV.OpticalEndpointCurrent

/-! Control the cone aperture by the time integral of the squared hopping. In particular there is no path minimum in this estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

theorem flow_quant {f : ℝ→ℝ} (h : ∀ t,0≤t → ∃ a≤0,HasDerivAt f a t) :
    AntitoneOn f (Ici 0) := by
  have u (t : ℝ) (p : t∈Ici (0:ℝ)) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨a,ha,hd⟩ := h t p
    exact ⟨hd.differentiableAt,hd.deriv.trans_le ha⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(u t ht).1.continuousAt.continuousWithinAt)
    (fun t ht=>(u t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht=>(u t (interior_subset ht)).2)

def accum (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖^2

theorem accum_d (v : Continuous V) (t : ℝ) : HasDerivAt (accum V) (‖V t‖^2) t :=
  intervalIntegral.integral_hasDerivAt_right ((v.norm.pow 2).intervalIntegrable 0 t)
    (v.norm.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (v.norm.pow 2).continuousAt

theorem accum_mono (v : Continuous V) : Monotone (accum V) :=
  monotone_of_hasDerivAt_nonneg (accum_d v) fun _ => sq_nonneg _

theorem accum_nn (V : ℝ→ℂ) (ht : 0≤t) : 0≤accum V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _

theorem off_le (m : ℝ) (V : ℝ→ℂ) (t : ℝ) :
    off m V t ≤ ‖V t‖*‖y m V t‖*‖x m V t‖ := by
  unfold off
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

theorem quotient_slope {a b u c j : ℝ} (hm : 0<m) (hj : 0<j) (e : j=b^2-a^2)
    (hc : c≤u*b*a) :
    4*m * ((2*(-m*a^2+c)*j - a^2*(2*m*(b^2+a^2)))/j^2) - u^2 ≤ 0 := by
  rw [sub_nonpos,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hj)]
  have h := mul_le_mul_of_nonneg_right hc (show 0≤8*m*j by positivity)
  have k := sq_nonneg (4*m*a*b-u*j)
  nlinarith only [h,k,congrArg (fun z=>8*m^2*a^2*z) e]

theorem aperture (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    4*m*(‖x m V t‖^2/flux m V t) ≤ accum V t := by
  let f (s : ℝ) := 4*m*(‖x m V s‖^2/flux m V s)-accum V s
  have h : AntitoneOn f (Ici 0) := by
    apply flow_quant
    intro s hs
    have j := zero_lt_one.trans_le (flux_one hm v hs)
    refine ⟨_,?_,(((dx2 m v s).div (dflux m v s) j.ne').const_mul (4*m)).sub (accum_d v s)⟩
    exact quotient_slope hm j rfl (off_le ..)
  have a := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have z : f 0=0 := by simp [f,x_zero m v,accum]
  exact sub_nonpos.mp (a.trans_eq z)

def expense (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := 1+accum V t/(4*m)

theorem expense_pos (hm : 0<m) (V : ℝ→ℂ) (ht : 0≤t) : 0<expense m V t := by
  have p:=accum_nn V ht
  unfold expense
  positivity

theorem y_budget (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    ‖y m V t‖^2≤expense m V t*flux m V t := by
  have p:=zero_lt_one.trans_le (flux_one hm v ht)
  have a:=aperture hm v ht
  rw [←mul_div_assoc,div_le_iff₀ p] at a
  rw [expense,add_mul,one_mul]
  have b : ‖y m V t‖^2=flux m V t+‖x m V t‖^2 := by simp [flux]
  rw [b,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm ..).trans_le a

end Flow

end UV.OpticalMoment
