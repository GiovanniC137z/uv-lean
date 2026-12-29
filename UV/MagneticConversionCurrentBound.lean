import UV.MagneticConversionSourceBound

/-! The current restricted to the vacuum is bounded in the original Hilbert norm. -/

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


theorem Compatible.current [SecondCountableTopology (Lp ℂ 2 μ)]
    {g:S→X} (a:Test B u g):
    ∃ C:ℝ,∀ v∈K.D,‖pair g (fun c=>A.localValue D u (F.U c v))‖≤C*‖v‖:=by
  obtain ⟨m,e,L,l,q⟩:=a
  have c:0≤D.factor L:=mul_nonneg (mul_nonneg l (mul_nonneg D.cp (by norm_num))) (size_nn ..)
  have t:0≤∑' n,fee n*cost n:=tsum_nonneg (fun n=>mul_nonneg (fee_pos n).le (cost_pos n).le)
  refine ⟨(∑' n,fee n*cost n)*D.factor L*(0+2:ℝ),fun v h=>?_⟩
  have b (x:S):⟪g x,A.localValue D u (F.U x v)⟫=
      ⟪g x,D.readout B u (Channel.slide F x (A.finite 0 v))⟫:=by
    rw [p.tested u (K.stable _ h x) (e x),A.finite_shift h]
  unfold pair
  simp_rw [b]
  have y:=mul_le_mul_of_nonneg_left (A.limited 0 h) (mul_nonneg t c)
  rw [Nat.cast_zero,←mul_assoc] at y
  exact (D.charged B u F m l q (p.mem h 0)).trans y


end Removal
end UV.Conversion
