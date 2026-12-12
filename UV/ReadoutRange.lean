import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import UV.RevisionGaussExchange

/-! A kinetic readout on the completed range of a single transverse
mode on the chosen sector plane. A dense range need not be closed. -/
noncomputable section
open MeasureTheory Set Real
open scoped ComplexInnerProductSpace
namespace UV.Readout

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : Submodule ℂ H) [R.HasOrthogonalProjection]

/-- In kinetic-unit coordinates the original amplitude is divided by √X. -/
def response (v : H) (X : ℝ) :=
  ‖(innerSL ℂ (((√X : ℂ)⁻¹) • v)).comp R.subtypeL‖^2

theorem readout (v : H) :
    (innerSL ℂ v).comp R.subtypeL = innerSL ℂ (R.orthogonalProjection v) := by
  ext u
  simp

theorem variance {v : H} (hv : ‖v‖=1) {X : ℝ} (hx : 0<X) :
    X * response R v X = ‖R.orthogonalProjection v‖^2 ∧
    ‖R.orthogonalProjection v‖^2 ≤ 1 := by
  constructor
  · rw [response,readout,innerSL_apply_norm,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,sq_sqrt hx.le]
    field_simp
  · have h := R.norm_orthogonalProjection_apply_le v
    nlinarith [norm_nonneg (R.orthogonalProjection v)]

theorem saturated {v : H} (hv : ‖v‖=1) {X : ℝ} (hx : 0<X) (ν : Measure ℝ)
    (hp : ∀ᵐ s ∂ν, 0<s) (hi : Integrable (fun s => X/(X+s)) ν)
    (h : X*response R v X = 1 + ∫ s, X/(X+s) ∂ν) :
    v ∈ R ∧ response R v X = 1/X ∧ ν = 0 := by
  obtain ⟨ha,hb⟩ := variance R hv hx
  have hn : ∀ᵐ s ∂ν, 0 ≤ X/(X+s) := hp.mono (fun s hs => by positivity)
  have hz : (∫ s, X/(X+s) ∂ν) = 0 := by linarith [integral_nonneg_of_ae hn]
  rw [hz,add_zero] at h
  refine ⟨(R.mem_iff_norm_starProjection v).2 ?_,(eq_div_iff hx.ne').2 (by linarith),?_⟩
  · change ‖R.orthogonalProjection v‖ = _
    nlinarith [norm_nonneg (R.orthogonalProjection v)]
  · have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
    have hfalse : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hp,he] with s hs heq
      exact (ne_of_gt (by positivity : 0 < X/(X+s))) heq
    simpa [ae_iff] using hfalse

end UV.Readout
