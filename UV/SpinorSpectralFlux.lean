import UV.SpinorSpectralMagnetic
import UV.PhotonPositiveBand

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real
open scoped Topology ContDiff

def flux (f : ℝ → ℝ) (r R : ℝ) :=
  ∫ k in momentumAnnulus r R, ∑ i, radialScalarHessian (fun x => 2*f x) k i i

theorem flux_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {r R : ℝ}
    (hr : 0<r) (hR : r ≤ R) :
    flux f r R = 8*π^2*(R^4*deriv f (R^2)-r^4*deriv f (r^2)) := by
  obtain ⟨h₁,hp⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf
  obtain ⟨h₂,hq⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hp
  have p (x : ℝ) (hx : 0<x) : HasDerivAt (fun x => 2*f x) (2*deriv f x) x :=
    (h₁.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul 2
  have q (x : ℝ) (hx : 0<x) : HasDerivAt (fun x => 2*deriv f x) (2*deriv (deriv f) x) x :=
    (h₂.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul 2
  have H := generalContactDifference_flux p q (continuousOn_const.mul hq.continuousOn) hr
    (by positivity) hR 1
  simp only [generalContactDifference,←Finset.mul_sum,integral_const_mul,zpow_neg,zpow_ofNat] at H
  unfold flux
  field_simp at H
  linarith

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}

theorem Data.flux_limit (D : Data μ a) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Tendsto (fun R => flux (weight μ a b) r R/R^2) atTop (𝓝 (8*π^2)) := by
  have t : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
  have g := tendsto_const_nhds (x:=r^4*deriv (weight μ a b) (r^2)) |>.div_atTop t
  have l := (((D.slope_limits hb).1.comp t).sub g).const_mul (8*π^2)
  rw [sub_zero,mul_one] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop r] with R hR
  have h := hr.trans_le hR
  rw [flux_eq (D.smooth hb) hr hR]
  simp only [Function.comp_apply]
  field_simp

theorem Data.magnetic_divergence (D : Data μ a) {b B : ℝ} (hb : 0 < b) (hB : B ≠ 0)
    (R : ℝ) :
    ¬ IntegrableOn (fun u => -(1/(8*π^2)) *
      ∑' n : ℕ, cell (weight μ a b) (2*|B|) (u+n*(2*|B|))) (Ioi R) := by
  let c := B^2/(24*π^2)
  have h : 0 < c := by unfold c; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((D.magnetic hb hB).2.eventually (lt_mem_nhds (half_lt_self h)))
  intro hi
  let t := max 1 (max T R)
  have ht : 0<t := zero_lt_one.trans_le (le_max_left _ _)
  have hR : R ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have h₁ : T ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  refine PhotonSewing.not_integrable_of_inverse_tail (half_pos h) ht ?_
    (hi.mono_set (Ioi_subset_Ioi hR))
  intro x hx
  rw [div_le_iff₀ (ht.trans hx),mul_comm]
  exact (hT _ (h₁.trans hx.le)).le

end UV.SpinorSpectral
