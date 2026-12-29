import UV.MagneticConversionClusterMass

/-! Spatial tail of the smeared massive covariance before integrating the Schwinger parameter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

def massL1 (F:Field):ℝ:=∫ z:S × S,‖F.h z.1‖*‖F.h z.2‖
theorem massL1_nonneg (F:Field):0≤massL1 F:=
  integral_nonneg fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem smooth_tail (F:Field) {R:ℝ} (b:∀ u,F.h u≠0→‖u‖≤R)
    {s t:ℝ} (x:S) (q:0<s) (d:1+4*R≤‖x‖) (n:ℕ):
    (1+‖x‖)^n*‖smooth F.h s t x‖≤massL1 F*(32^(n+2)*(n+2).factorial*s^(n+2)):=by
  let c:ℝ:=32^(n+2)*(n+2).factorial*s^(n+2)
  have h:Integrable (fun x=>‖F.h x‖):= (F.cont.integrable_of_hasCompactSupport F.support).norm
  have g:Integrable (fun z:S × S=>‖F.h z.1‖*‖F.h z.2‖*c):=(h.mul_prod h).mul_const _
  unfold smooth massL1
  rw [←Real.norm_of_nonneg (by positivity:0≤(1+‖x‖)^n),←norm_mul,←integral_const_mul,
    ←integral_mul_const]
  apply norm_integral_le_of_norm_le g
  filter_upwards with z
  rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (show 0≤heat s t (x+z.1-z.2) from (exp_pos _).le)]
  by_cases u:F.h z.1=0
  · simp [u]
  by_cases v:F.h z.2=0
  · simp [v]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (heat_far _ _ _ q d (b _ u) (b _ v) n)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem mass_moment {M:ℝ} (p:0<M) (n:ℕ):
    IntegrableOn (fun s=>s^n*exp (-(M^2)*s)) (Ioi (0:ℝ)):=by
  simpa only [rpow_one,rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=(n:ℝ)) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) le_rfl
    (sq_pos_of_pos p)


end Cluster
end UV.Conversion
