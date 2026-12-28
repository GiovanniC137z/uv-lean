import UV.ParityAnalyticCayley

/-! Push the full-circle angular average through the stereographic
parameter. All integrals are Lebesgue integrals. The omitted endpoint
has measure zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open Metric Real

theorem angle_deriv (t : ℝ) : HasDerivAt angle (2*cauchy t) t :=
  (Real.hasDerivAt_arctan' t).const_mul 2

theorem angle_range : angle '' (univ : Set ℝ) = Ioo (-Real.pi) Real.pi := by
  ext t
  constructor
  · rintro ⟨s,_,rfl⟩
    have h := Real.arctan_mem_Ioo s
    exact ⟨by unfold angle;linarith [h.1],by unfold angle;linarith [h.2]⟩
  intro h
  obtain ⟨s,hs⟩ := show t/2∈range Real.arctan by
    rw [Real.range_arctan]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨s,trivial,?_⟩
  rw [angle,hs]
  ring

theorem angular_transform (g : ℝ → ℝ) :
    (∫ t in -Real.pi..Real.pi,g t)=2*(∫ t,cauchy t * g (angle t)) := by
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s:=univ) (f:=angle) (f':=fun t => 2*cauchy t) MeasurableSet.univ
    (fun x _ => (angle_deriv x).hasDerivWithinAt) (fun _ _ _ _ h =>
      mul_le_mul_of_nonneg_left (Real.arctan_mono h) (by norm_num)) g
  rw [angle_range,setIntegral_univ] at he
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi),
    ←integral_Ioo_eq_integral_Ioc,he]
  simp only [smul_eq_mul,mul_assoc,integral_const_mul]

theorem circle_stereo (f : ℂ → ℝ) (r : ℝ) :
    (∫ t,cauchy t * f (circleMap 0 r (angle t)))=Real.pi*Real.circleAverage f 0 r := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ))]
  rw [zero_add,show 2*Real.pi + -Real.pi=Real.pi by ring,
    angular_transform (fun θ => f (circleMap 0 r θ)),smul_eq_mul]
  field_simp

def AtHeight (F : ℂ → ℂ) (x y : ℝ) : ℝ := (F ((x:ℂ)+(y:ℂ)*I)).im

def UpperAnalytic (F : ℂ → ℂ) := ∀ z : ℂ,0<z.im → DifferentiableAt ℂ F z

theorem upper_comp {F : ℂ → ℂ} (hf : UpperAnalytic F) {y a : ℝ}
    (x : ℝ) (hy : 0<y) (ha : 0<a) {z : ℂ} (hz : ‖z‖<1) :
    DifferentiableAt ℂ (F ∘ liftPoint x y a) z := by
  apply (hf _ (lifted_above x hy ha hz)).comp
  exact differentiableAt_const _ |>.add ((cay_diff (cay_denom hz)).const_mul _)

theorem disk_mean {F : ℂ → ℂ} (hf : UpperAnalytic F) {y a r : ℝ}
    (x : ℝ) (hy : 0<y) (ha : 0<a) (hr : |r|<1) :
    (∫ t,cauchy t * (F (liftPoint x y a (circleMap 0 r (angle t)))).im)=
      Real.pi*AtHeight F x (y+a) := by
  let g := F ∘ liftPoint x y a
  have hg : ∀ z∈closedBall (0:ℂ) |r|,DifferentiableAt ℂ g z := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact upper_comp hf x hy ha (hz.trans_lt hr)
  have hi : CircleIntegrable g 0 r := by
    apply ContinuousOn.circleIntegrable'
    exact fun z hz => (hg _ (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  change (∫ t,cauchy t*(Complex.imCLM ∘ g) (circleMap 0 r (angle t)))=_
  rw [circle_stereo,Complex.imCLM.circleAverage_comp_comm hi,
    circleAverage_of_differentiable_on hg]
  simp only [g,Function.comp_apply,lift_zero,Complex.imCLM_apply,AtHeight]

end UV.ParityFinish
