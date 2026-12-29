import UV.MagneticConversionFock

/-! The cost of testing the annihilation row grows at most linearly with the remaining occupation cutoff, with no restriction on normal excitations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
variable {α:Type} [MeasurableSpace α] {ν:Measure α}
  {F:Free μ} {B:Chart μ η} {K:Core F B} {j:Kind}
local notation "π₀" => mom.prod ν
namespace Removal
variable (A:Removal K j ν)


def finite (n:ℕ) (v:X) (z:S×α):=B.cut n (A.atSlot v z)

theorem limited (n:ℕ) {v:X} (h:v∈K.D):size π₀ (A.finite n v)≤(n+2:ℝ)*‖v‖:=by
  apply (sq_le_sq₀ (size_nn ..) (by positivity)).mp
  rw [size_sq,mul_pow,Free.lp_sq v,←integral_const_mul]
  unfold finite
  rw [A.counting v h]
  refine integral_mono_of_nonneg (.of_forall fun x=>?_)
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp
      (Lp.memLp v)).const_mul _) (.of_forall fun x=>?_)
  · dsimp only [Pi.zero_apply];split <;>positivity
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · next e=>exact_mod_cast j.bound _ n e
  positivity

include K in
theorem cut_U (n:ℕ) (v:X) (c:S):B.cut n (F.U c v)=F.U c (B.cut n v):=by
  apply Lp.ext
  filter_upwards [K.sector n v,K.sector n (F.U c v),F.U_ae c v,F.U_ae c (B.cut n v)] with x a b p q
  rw [q,b,p,a]
  split <;>simp


end Removal
end UV.Conversion
