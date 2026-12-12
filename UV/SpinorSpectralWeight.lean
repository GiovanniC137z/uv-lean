import UV.SpinorSpectralAnnulus

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Real Filter
open scoped Topology ContDiff

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}

theorem kernel_smooth (h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s)
    (ma : Measurable a) (j : ℕ) :
    ContDiffOn ℝ ∞ (kernel μ a j) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (kernel_deriv h ma _ hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (kernel_deriv h ma j hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_const.mul (ih (j+1))).congr (fun x hx => (kernel_deriv h ma j hx).deriv)

structure Data (μ : Measure ℝ) (a : ℝ → ℝ) : Prop where
  mass : 0 < μ.real univ
  measurable : Measurable a
  bound : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ √s

def g (μ : Measure ℝ) (a : ℝ → ℝ) (x : ℝ) :=
  x*(kernel μ (fun _ => 1) 0 x)^2+(kernel μ a 0 x)^2

def weight (μ : Measure ℝ) (a : ℝ → ℝ) (b x : ℝ) := -log (g μ a x/g μ a b)

namespace Data
variable (D : Data μ a)
include D

omit [IsFiniteMeasure μ] in
theorem vb : ∀ᵐ s ∂μ, 0 ≤ s ∧ |(1:ℝ)| ≤ 1+√s := by
  filter_upwards [D.bound] with s h using ⟨h.1,by simp⟩

omit [IsFiniteMeasure μ] in
theorem sb : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s := by
  filter_upwards [D.bound] with s h using ⟨h.1, h.2.trans (le_add_of_nonneg_left zero_le_one)⟩

theorem g_pos {x : ℝ} (hx : 0 < x) : 0 < g μ a x := by
  have hk : 0 < kernel μ (fun _ => 1) 0 x := by
    have hn : 0 ≤ᵐ[μ] fun s => (1:ℝ)/(x+s)^(0+1 : ℕ) := by
      filter_upwards [D.bound] with s h
      have hs := h.1
      change (0:ℝ) ≤ 1/(x+s)^(0+1 : ℕ)
      positivity
    apply (integral_pos_iff_support_of_nonneg_ae hn (kernel_int D.vb measurable_const 0 hx)).mpr
    have he : Function.support (fun s => (1:ℝ)/(x+s)^(0+1 : ℕ)) =ᵐ[μ] univ := by
      filter_upwards [D.bound] with s h
      have hs := h.1
      exact propext (iff_of_true (show (1:ℝ)/(x+s)^(0+1 : ℕ) ≠ 0 by positivity) (mem_univ s))
    rw [measure_congr he]
    exact ENNReal.toReal_pos_iff.mp D.mass |>.1
  unfold g
  positivity

theorem smooth {b : ℝ} (hb : 0 < b) : ContDiffOn ℝ ∞ (weight μ a b) (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (g μ a) (Ioi 0) :=
    (contDiffOn_id.mul ((kernel_smooth D.vb measurable_const 0).pow 2)).add
      ((kernel_smooth D.sb D.measurable 0).pow 2)
  exact ((h.div_const _).log (fun _ hx => div_ne_zero (D.g_pos hx).ne' (D.g_pos hb).ne')).neg

theorem asymptotic :
    Tendsto (fun x => x*g μ a x) atTop (𝓝 (μ.real univ ^ 2)) := by
  have hv := vector_limit (D.bound.mono (fun _ h => h.1)) 0
  have hu := scalar_limit D.bound D.measurable 0
  simp only [iteratedDeriv_zero,Nat.zero_add,pow_one,pow_zero,Nat.factorial_zero,
    Nat.cast_one,one_mul] at hv hu
  have h := (hv.pow 2).add (hu.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [mul_pow (√x),sq_sqrt hx.le,g]
  ring

theorem shell_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => 2*weight μ a b ((2*R)^2)-2*weight μ a b (R^2)) atTop
      (𝓝 (4*log 2)) := by
  have h := D.asymptotic.log (pow_ne_zero _ D.mass.ne')
  have ht : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
  have l := ((h.comp ht).sub (h.comp (ht.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))))).const_mul 2
  rw [sub_self,mul_zero] at l
  have l' := l.add_const (4*log 2)
  rw [zero_add] at l'
  apply l'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have h₂ : 0 < (2*R)^2 := by positivity
  have h₁ : 0 < R^2 := by positivity
  simp only [Function.comp_def,id_eq,weight]
  rw [log_mul h₁.ne' (D.g_pos h₁).ne',log_mul h₂.ne' (D.g_pos h₂).ne',
    log_div (D.g_pos h₂).ne' (D.g_pos hb).ne',log_div (D.g_pos h₁).ne' (D.g_pos hb).ne',
    log_pow,log_pow,log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne']
  push_cast
  ring

theorem compensation_bound {b r₀ : ℝ} (hb : 0 < b) (e : ℝ) (M : DiracMomentum → Op)
    (ht : IntegrableOn (fun k => J e (deriv (weight μ a b)) (deriv (deriv (weight μ a b))) k + M k)
      (momentumExterior r₀)) :
    ENNReal.ofReal (4*e^2*(2*π^2)*log 2) ≤
      liminf (fun R : ℝ => ENNReal.ofReal ((∫ k in shell R, ‖M k‖)/R^2)) atTop := by
  obtain ⟨hf,hs⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (D.smooth hb)
  obtain ⟨hp,hq⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hs
  exact compensation (fun x hx => (hf.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    (fun x hx => (hp.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    hq.continuousOn (D.shell_limit hb) e M ht

end Data
end UV.SpinorSpectral
