import UV.OpticalEndpointLightDiagonal
import UV.OpticalEndpointLightSelection
import UV.OpticalEndpointLightSpread

/-! For the normalized real transverse coordinate i(a†−a)/√(2k), the even Euclidean matrix element gives precisely the Stieltjes transform of the probability law at every nonzero carrier frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)
variable [CompleteSpace V] [CompleteSpace Z]
open Resolution
variable {μ:ℝ} {x:M.D} (h:M.Wave μ x) (t:‖M.base x‖=1)
variable (f:M.Bottom μ)
open UV.RadialPhoton

open Transfer
def coordinate (x:M.D):Ladder Z:=(Complex.I/((√(2*M.k):ℝ):ℂ)) • M.Y x
def covariance (μ:ℝ) (x:M.D) (t:ℝ):ℝ:=
  ⟪M.coordinate x,flow M.basis (M.coordinate x) (M.freq μ) t⟫.re
def response (μ:ℝ) (x:M.D) (ν:ℝ):ℝ:=
  2*(∫ t in Ioi (0:ℝ),cos (ν*t)*M.covariance μ x t)

theorem scaled (v:Ladder Z) (c:ℂ) (d:M.Modes→ℝ) (t:ℝ):
    flow M.basis (c • v) d t=c • flow M.basis v d t:=by
  apply M.basis.repr.injective
  refine lp.ext <| funext fun i=>?_
  rw [M.basis.repr_apply_apply,M.basis.repr_apply_apply,inner_smul_right,flow_at,
    flow_at,inner_smul_right,mul_left_comm]

theorem cov_eq (μ:ℝ) (x:M.D) (t:ℝ):
    M.covariance μ x t=(2*M.k)⁻¹*⟪M.Y x,flow M.basis (M.Y x) (M.freq μ) t⟫.re:=by
  have p:=M.pos
  rw [covariance,coordinate,M.scaled,inner_smul_left,inner_smul_right,←mul_assoc,
    Complex.conj_mul',norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),one_div,←Complex.ofReal_pow,inv_pow,
    Real.sq_sqrt (by positivity),Complex.re_ofReal_mul]

include h f in
theorem active_entry (i:M.Modes) (a:coeff M.basis (M.Y x) i≠0):M.k≤M.freq μ i:=by
  by_contra! k
  exact a (by change ‖M.entry x i‖^2=0;rw [M.threshold f h i k,norm_zero];norm_num)

include h t f
theorem stieltjes (ν:ℝ) (z:ν≠0):
    M.response μ x ν=photonTransform (M.law μ x) (ν^2):=by
  have a:=Atoms.inverse_sum _ _ (M.mass_nn f h) (M.unit_mass h t) (M.above h f)
    (sq_nonneg _) _ (sq_pos_of_ne_zero z)
  have d:=weighted_cos _ _ M.pos _ (M.active_entry h f) ν
  have w (s:ℝ):cos (ν*s)*M.covariance μ x s=
      (2*M.k)⁻¹*(cos (ν*s)*⟪M.Y x,flow M.basis (M.Y x) (M.freq μ) s⟫.re):=by
    rw [M.cov_eq,mul_left_comm]
  unfold response
  simp_rw [w]
  rw [integral_const_mul,d,←tsum_mul_left,←tsum_mul_left]
  refine (tsum_congr fun i=>?_).trans a.tsum_eq
  change 2*((2*M.k)⁻¹*(M.intensity x i*(M.freq μ i/(ν^2+M.freq μ i^2))))=_
  rw [mass,gap2]
  ring

end Mode

end UV.RadialLight
