import UV.OpticalEndpointFormSections

/-! Each radial occupation coefficient is a literal test. Evaluation intertwines the Hilbert-valued derivative with differentiation in one scalar channel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
variable {I:Type} [DecidableEq I]


variable (d:Chart) (i:I) (x:C ℂ) (y:C (FiniteVec I))

theorem place_at (r:ℝ):
    wave (embed I) (place i x) r=wave scalar x r • atom i:=
  Finsupp.linearCombination_single _ _ _
theorem piece_at (r:ℝ):
    ⟪atom i,wave (embed I) y r⟫=wave scalar (piece i y) r:=by
  rw [basis_pair,wave,embed_at];rfl

theorem place_deriv (r:ℝ):
    deriv (wave (embed I) (place i x)) r=deriv (wave scalar x) r • atom i:=by
  rw [show wave (embed I) (place i x)=(fun t=>wave scalar x t • atom i) from funext (place_at i x)]
  exact ((wave_deriv scalar x r).smul_const (atom i)).deriv

theorem piece_deriv (r:ℝ):
    ⟪atom i,deriv (wave (embed I) y) r⟫=deriv (wave scalar (piece i y)) r:=by
  have a:=((hasDerivAt_const r (atom i)).inner ℂ (wave_deriv (embed I) y r)).deriv
  simp only [piece_at,inner_zero_left,add_zero] at a
  exact a.symm

theorem slice_inner (r:ℝ):
    ⟪wave (embed I) (place i x) r,wave (embed I) y r⟫=
      ⟪wave scalar x r,wave scalar (piece i y) r⟫:=by
  rw [place_at,inner_smul_left,piece_at,RCLike.inner_apply,mul_comm]

theorem slot_inner :
    ⟪joint d I (place i x),joint d I y⟫=⟪rad d x,rad d (piece i y)⟫:=by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  unfold joint rad
  filter_upwards [d.lift_rep (embed I) (place i x),d.lift_rep (embed I) y,
    d.lift_rep scalar x,d.lift_rep scalar (piece i y)] with r a b c h
  simp only [a,b,c,h,Chart.field,←Complex.coe_smul,inner_smul_left,inner_smul_right,slice_inner]

theorem slot_norm: ‖joint d I (place i x)‖=‖rad d x‖:=by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜:=ℂ),
    norm_sq_eq_re_inner (𝕜:=ℂ),slot_inner,read_place]

theorem slot_kinetic:
    d.kinetic (embed I) (place i x) y=d.kinetic scalar x (piece i y):=by
  unfold Chart.kinetic
  apply integral_congr_ae
  filter_upwards with r
  rw [place_deriv,Chart.flux,Chart.flux,←Complex.coe_smul,←Complex.coe_smul,
    inner_smul_right,inner_smul_left,piece_deriv,inner_smul_right,RCLike.inner_apply,
    mul_comm (conj _)]

end Lowest

end UV.WilsonForm
