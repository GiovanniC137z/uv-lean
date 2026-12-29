import UV.MagneticConversionRead

/-! Tests simultaneously control both measurements. Only the adjoint test is truncated. An arbitrary number of occupied slots and arbitrarily small widths reappear in the separation argument. -/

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
namespace Chart
variable (B:Chart μ η)


def Fast (u:Ratio Λ) (w:X):Prop:=∃ L:ℝ,0≤L ∧ ∀ j,‖B.act (u.piece j) w‖≤L*fee j

def trunc (u t:Ratio Λ) (n:ℕ):Mask Λ where
  val x:=if B.count x≤n ∧ (u.val x)⁻¹≤n ∧ (t.val x)⁻¹≤n then 1 else 0
  m:=Measurable.ite ((measurableSet_le B.cm measurable_const).inter
      ((measurableSet_le u.m.inv measurable_const).inter (measurableSet_le t.m.inv measurable_const)))
      measurable_const measurable_const
  nn _:=by split <;>norm_num
  cap _:=by split <;>norm_num

theorem trunc_cut (u t:Ratio Λ) (n:ℕ) (w:X):
    B.cut n (B.act (B.trunc u t n) w)=B.act (B.trunc u t n) w:=by
  apply B.J.injective;apply Lp.ext
  unfold cut
  filter_upwards [B.val (B.sector n) (B.act (B.trunc u t n) w),B.val (B.trunc u t n) w] with x a b
  rw [a,b]
  by_cases e:B.count x≤n <;>simp [sector,trunc,e]

theorem trunc_fast (u t r:Ratio Λ) (h:r=u∨r=t) (n:ℕ) (w:X):
    B.Fast r (B.act (B.trunc u t n) w):=by
  have c:=radiusCost_pos
  refine ⟨(radiusCost*(n:ℝ)^7)*‖w‖,by positivity,fun j=>?_⟩
  rw [←B.J.norm_map,←B.J.norm_map w,mul_right_comm _ ‖B.J w‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.val (r.piece j) (B.act (B.trunc u t n) w),B.val (B.trunc u t n) w] with x a b
  rw [a,b,trunc]
  simp only
  split
  · rename_i e
    rw [Complex.ofReal_one,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((r.piece j).nn x)]
    refine mul_le_mul_of_nonneg_right ((radius_estimate (r.pos x) (r.cap x) j).trans ?_) (norm_nonneg _)
    rw [mul_right_comm radiusCost]
    apply mul_le_mul_of_nonneg_right _ (fee_pos j).le
    apply mul_le_mul_of_nonneg_left _ c.le
    exact pow_le_pow_left₀ (inv_nonneg.mpr (r.pos x).le) (by rcases h with rfl|rfl;exact e.2.1;exact e.2.2) _
  · simp only [Complex.ofReal_zero,zero_mul,mul_zero,norm_zero]
    have b:=fee_pos j
    positivity

theorem trunc_id (u t:Ratio Λ) (n:ℕ) (w:X):
    B.act (B.trunc u t n) (B.act (B.trunc u t n) w)=B.act (B.trunc u t n) w:=by
  apply B.J.injective;apply Lp.ext
  filter_upwards [B.val (B.trunc u t n) (B.act (B.trunc u t n) w),B.val (B.trunc u t n) w] with x a b
  rw [a,b];simp only [trunc];split <;>simp


end Chart
end UV.Conversion
