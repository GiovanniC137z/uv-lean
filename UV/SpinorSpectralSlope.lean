import UV.SpinorSpectralWeight

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Real Filter
open scoped Topology ContDiff

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}

def G₁ (V U : ℝ → ℝ) (x : ℝ) :=
  V x ^ 2 + 2*x*V x*deriv V x + 2*U x*deriv U x

def G₂ (V U : ℝ → ℝ) (x : ℝ) :=
  4*V x*deriv V x + 2*x*((deriv V x)^2+V x*deriv (deriv V) x)
    + 2*((deriv U x)^2+U x*deriv (deriv U) x)

theorem g_jets {V U : ℝ → ℝ} (hv : ContDiffOn ℝ ∞ V (Ioi 0))
    (hu : ContDiffOn ℝ ∞ U (Ioi 0)) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun y => y*(V y)^2+(U y)^2) (G₁ V U x) x ∧
    HasDerivAt (G₁ V U) (G₂ V U x) x := by
  have jets (f : ℝ → ℝ) (h : ContDiffOn ℝ ∞ f (Ioi 0)) :
      HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi] at h
    exact ⟨(h.1.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt,
      ((h.2.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt⟩
  obtain ⟨v,v'⟩ := jets _ hv
  obtain ⟨u,u'⟩ := jets _ hu
  constructor
  · convert ((hasDerivAt_id' x).mul (v.pow 2)).add (u.pow 2) using 1
    simp [G₁]
    ring
  convert ((v.pow 2).add ((((hasDerivAt_id' x).const_mul 2).mul v).mul v')).add
    ((u.const_mul 2).mul u') using 1
  simp [G₂]
  ring

namespace Data
variable (D : Data μ a)
include D
local notation "V" => kernel μ (fun _ => 1) 0
local notation "U" => kernel μ a 0
local notation "M" => μ.real univ

theorem jet_limits :
    Tendsto (fun x => x^2 * G₁ V U x) atTop (𝓝 (-(M^2))) ∧
    Tendsto (fun x => x^3 * G₂ V U x) atTop (𝓝 (2*M^2)) := by
  have h := D.bound.mono (fun _ h => h.1)
  have v := vector_limit h 0
  have v' := vector_limit h 1
  have v'' := vector_limit h 2
  have u := scalar_limit D.bound D.measurable 0
  have u' := scalar_limit D.bound D.measurable 1
  have u'' := scalar_limit D.bound D.measurable 2
  norm_num [iteratedDeriv_one,iteratedDeriv_succ,Nat.factorial] at v v' v'' u u' u''
  constructor
  · have l := ((v.pow 2).add ((v.const_mul 2).mul v')).add ((u.const_mul 2).mul u')
    convert l.congr' _ using 1
    · congr 1
      ring
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold G₁
    linear_combination 2 * kernel μ a 0 x * deriv U x * x * (Real.sq_sqrt hx.le)
  have l := (((v.const_mul 4).mul v').add
    (((v'.pow 2).add (v.mul v'')).const_mul 2)).add
    (((u'.pow 2).add (u.mul u'')).const_mul 2)
  convert l.congr' _ using 1
  · congr 1
    ring
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold G₂
  linear_combination 2 * x^2 * ((deriv U x)^2 + U x * deriv (deriv U) x) * (sq_sqrt hx.le)

theorem log_jets {x b : ℝ} (hx : 0<x) (hb : 0<b) :
    deriv (weight μ a b) x = - G₁ V U x / g μ a x ∧
    deriv (deriv (weight μ a b)) x =
      (G₁ V U x/g μ a x)^2 - G₂ V U x/g μ a x := by
  have H (r : ℝ) (hr : 0<r) : HasDerivAt (g μ a) (G₁ V U r) r ∧
      HasDerivAt (G₁ V U) (G₂ V U r) r :=
    g_jets (kernel_smooth D.vb measurable_const _) (kernel_smooth D.sb D.measurable _) hr
  have fst (r : ℝ) (hr : 0<r) : deriv (weight μ a b) r = - G₁ V U r/g μ a r := by
    have h := D.g_pos hr
    have c := D.g_pos hb
    rw [show deriv (weight μ a b) r = _ from
      (((H r hr).1.div_const (g μ a b)).log (div_ne_zero h.ne' c.ne')).neg.deriv]
    field_simp
  have he : deriv (weight μ a b) =ᶠ[𝓝 x] fun r => - G₁ V U r/g μ a r := by
    filter_upwards [lt_mem_nhds hx] with r h using fst r h
  have h := D.g_pos hx
  refine ⟨fst x hx,?_⟩
  rw [(((H x hx).2.neg.div (H x hx).1 h.ne').congr_of_eventuallyEq he).deriv]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem slope_limits {b : ℝ} (hb : 0<b) :
    Tendsto (fun x => x * deriv (weight μ a b) x) atTop (𝓝 1) ∧
    Tendsto (fun x => x^2 * deriv (deriv (weight μ a b)) x) atTop (𝓝 (-1)) := by
  have hm := D.mass
  have t := D.jet_limits.1.div D.asymptotic (by positivity)
  have u := D.jet_limits.2.div D.asymptotic (by positivity)
  constructor
  · have l := t.neg
    rw [show -(-(M^2)/M^2) = 1 by field_simp] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [(D.log_jets hx hb).1]
    simp only [Pi.div_apply]
    have h := D.g_pos hx
    field_simp
  have l := (t.pow 2).sub u
  rw [show (-(M^2)/M^2)^2 - 2*M^2/M^2 = -1 by field_simp; ring] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [(D.log_jets hx hb).2]
  simp only [Pi.div_apply]
  have h := D.g_pos hx
  field_simp

end Data
end UV.SpinorSpectral
