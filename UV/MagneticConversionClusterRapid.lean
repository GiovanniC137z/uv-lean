import UV.MagneticConversionClusterCovariance
import UV.MagneticConversionClusterSmoothing

/-! Uniform polynomial decay to arbitrary order, with no lower time separation. This estimate follows from the mass and compact smearing. -/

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

theorem far_bound (F:Field) {R:ℝ} (b:∀ u,F.h u≠0→‖u‖≤R)
    (t:ℝ) (x:S) (d:1+4*R≤‖x‖) (n:ℕ):
    (1+‖x‖)^n*|massive F.M F.h t x|≤
    (16*π^2)⁻¹*(massL1 F*(32^(n+2)*(n+2).factorial)*
      ∫ s in Ioi (0:ℝ),s^n*exp (-(F.M^2)*s)):=by
  let C:=massL1 F*(32^(n+2)*(n+2).factorial)
  have a:=mass_moment F.positive n
  rw [massive,abs_mul,abs_of_pos (by positivity),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Real.norm_eq_abs,←Real.norm_of_nonneg (by positivity:0≤(1+‖x‖)^n),
    ←norm_mul,←integral_const_mul,←integral_const_mul]
  apply norm_integral_le_of_norm_le (a.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s q
  change 0<s at q
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (smooth_tail F b (t:=t) x q d n) (by positivity)).trans_eq ?_
  unfold C
  rw [pow_add s]
  field_simp

theorem Field.rapid (F:Field) (n:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ t x,(1+‖x‖)^n*|massive F.M F.h t x|≤C:=by
  obtain ⟨r,u⟩:=F.support.isCompact.isBounded.exists_norm_le
  let R:=max r 0
  have b:∀ x,F.h x≠0→‖x‖≤R:=fun x h=>
    (u x (subset_tsupport F.h (show x∈Function.support F.h from h))).trans (le_max_left _ _)
  let C:ℝ:=(16*π^2)⁻¹*(massL1 F*(32^(n+2)*(n+2).factorial)*
      ∫ s in Ioi (0:ℝ),s^n*exp (-(F.M^2)*s))
  have p:0≤R:=le_max_right _ _
  refine ⟨max C ((1+(1+4*R))^n*2),le_max_of_le_right (by positivity),fun t x=>?_⟩
  rcases le_total (1+4*R) ‖x‖ with h|h
  · exact le_max_of_le_left (far_bound F b t x h n)
  exact le_max_of_le_right (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add_left h 1) n) (F.near t x) (abs_nonneg _) (by positivity))


end Cluster
end UV.Conversion
