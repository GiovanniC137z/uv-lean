import UV.MagneticConversionTest

/-! At a fixed center the dual of every truncated test is bounded in the original physical norm. The constant can depend on the test, while its estimate covers every vector in the dense domain. -/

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
variable [SFinite ν] (D:Channel ν) (u:Ratio Λ)
variable {A D} (p:A.Compatible D)
include p


theorem Compatible.dual {w:X} {k:ℕ} (q:B.cut k w=w) (a:B.Fast u w):
    ∃ C:ℝ,∀ v∈K.D,‖⟪w,A.localValue D u v⟫‖≤C*‖v‖:=by
  obtain ⟨L,l,b⟩:=a
  let H:=L*(D.C*6^5)*(size mom tail*size ν D.b)*(k+2:ℝ)
  refine ⟨(∑' n,fee n*cost n)*H,fun v h=>?_⟩
  rw [p.tested u h q]
  have e:=(innerSL ℂ w).hasSum (D.term_sum B u (p.mem h k))
  refine e.norm_le_of_bounded ((bill.hasSum.mul_right H).mul_right ‖v‖) ?_
  intro n
  change ‖⟪w,D.term B u n (A.finite k v)⟫‖≤_
  rw [Channel.term,B.swap]
  have j:=((D.poly n _).data (p.mem h k).1).2
  have g:0≤D.C*(6^5*cost n)*(size mom tail*size ν D.b):=
    mul_nonneg (D.poly n (A.finite k v)).1 (mul_nonneg (size_nn ..) (size_nn ..))
  refine (norm_inner_le_norm ..).trans ((mul_le_mul (b n)
    ((norm_integral_le_integral_norm _).trans (j.trans (mul_le_mul_of_nonneg_left (A.limited k h) g)))
      (norm_nonneg _) (mul_nonneg l (fee_pos _).le)).trans_eq ?_)
  unfold H;ring

theorem Compatible.limit {w:X} {k:ℕ} (q:B.cut k w=w) (a:B.Fast u w)
    {v:ℕ→X} (m:∀ n,v n∈K.D) (e:Tendsto v atTop (𝓝 0)):
    Tendsto (fun n=>⟪w,A.localValue D u (v n)⟫) atTop (𝓝 0):=by
  obtain ⟨C,h⟩:=p.dual u q a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have r:=e.norm.const_mul C
  rw [norm_zero,mul_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun _=>norm_nonneg _) (fun n=>h _ (m n))


end Removal
end UV.Conversion
