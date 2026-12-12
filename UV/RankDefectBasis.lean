import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Weighted multiplication on the pair continuum, without treating the
unbounded kinetic operator as a bounded map. The fiber H includes all spin
and angular coordinates, and μ is the invariant-mass measure. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace UV.SectorPlane.PairThreshold
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ}

abbrev Pair (μ : Measure ℝ) (H : Type*) [NormedAddCommGroup H] := Lp H 2 μ

def Acts (w : ℝ → ℝ) (x y : Pair μ H) : Prop :=
  ∀ᵐ s ∂μ, y s = (w s : ℂ) • x s

theorem acts_inner {w : ℝ → ℝ} {x y : Pair μ H} (ha : Acts w x y) :
    Integrable (fun s => w s * ‖x s‖^2) μ ∧
    inner ℂ x y = ((∫ s, w s * ‖x s‖^2 ∂μ : ℝ):ℂ) := by
  have he : (fun s => inner ℂ (x s) (y s)) =ᵐ[μ] fun s => ((w s * ‖x s‖^2:ℝ):ℂ) := by
    filter_upwards [ha] with s hs
    rw [hs,inner_smul_right,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hi := (L2.integrable_inner (𝕜:=ℂ) x y).congr he
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_re] using hi.re
  · rw [L2.inner_def,←integral_complex_ofReal]
    exact integral_congr_ae he

theorem acts_positive {w : ℝ → ℝ} {x y : Pair μ H} (ha : Acts w x y)
    (hw : ∀ᵐ s ∂μ, 0 < w s) (hx : x ≠ 0) : 0 < (inner ℂ x y).re := by
  obtain ⟨hi,he⟩ := acts_inner ha
  rw [he,Complex.ofReal_re]
  have hn : ∀ᵐ s ∂μ, 0 ≤ w s * ‖x s‖^2 :=
    hw.mono fun _ h => mul_nonneg h.le (sq_nonneg _)
  refine (integral_nonneg_of_ae hn).lt_of_ne fun h => hx ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  apply Lp.ext
  filter_upwards [hw,hz,Lp.coeFn_zero H 2 μ] with s hs h0 hz'
  change w s*‖x s‖^2 = 0 at h0
  rw [hz']
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hs.ne'))

theorem acts_symmetric {w : ℝ → ℝ} {x y u v : Pair μ H} (ha : Acts w x y)
    (hb : Acts w u v) : inner ℂ u y = inner ℂ v x := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with s h₁ h₂
  rw [h₁,h₂,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem acts_residual {w : ℝ → ℝ} {x y u v : Pair μ H} (ha : Acts w x y)
    (hb : Acts w u v) (c : ℂ) : Acts w (x-c • u) (y-c • v) := by
  unfold Acts
  filter_upwards [ha,hb,Lp.coeFn_sub x (c • u),Lp.coeFn_sub y (c • v),Lp.coeFn_smul c u,
    Lp.coeFn_smul c v] with s h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₄,h₃,Pi.sub_apply,h₅,h₆,Pi.smul_apply,h₁,h₂,smul_sub,smul_comm c]

end UV.SectorPlane.PairThreshold
