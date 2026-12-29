import UV.MagneticConversionScreen

/-! The expansion of the operator-valued width is literally the exponential in the normal coordinate. Heat and Poisson measurements can therefore share the same measured field. -/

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


theorem pure_sum {d:ℝ} (_p:0≤d) : Summable (fun n=>decay n d):=by
  have a:=decay_sum d 1
  simpa using a.summable

namespace Chart
variable (B:Chart μ η) (u:Ratio Λ)

theorem exp_sum {d:ℝ} (p:0≤d) (v:X):
    HasSum (fun n=>(decay n d:ℂ) • B.act (u.piece n) v) (B.act (u.actual d p) v):=by
  have s:Summable (fun n=>(decay n d:ℂ) • B.act (u.piece n) v):=by
    refine Summable.of_norm_bounded ((pure_sum p).mul_right ‖v‖) ?_
    intro n
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (decay_pos n p)]
    exact mul_le_mul_of_nonneg_left (B.contract _ _) (decay_pos n p)
  suffices e:(∑' n,(decay n d:ℂ) • B.act (u.piece n) v)=B.act (u.actual d p) v by
    exact e ▸ s.hasSum
  have a:=B.J.toContinuousLinearEquiv.toContinuousLinearMap.hasSum s.hasSum
  obtain ⟨k,h,r⟩:=series_ae a
  have g:∀ᵐ x ∂η,∀ n,B.J ((decay n d:ℂ) • B.act (u.piece n) v) x=
      ((1-u.val x)^n*decay n d:ℝ) • B.J v x:=by
    apply ae_all_iff.mpr;intro n
    rw [map_smul]
    filter_upwards [B.val (u.piece n) v,Lp.coeFn_smul (decay n d:ℂ) (B.J (B.act (u.piece n) v))]
      with x b e
    rw [e,Pi.smul_apply,b,←Complex.coe_smul,Complex.ofReal_mul,smul_eq_mul,smul_eq_mul]
    change (decay n d:ℂ)*(((1-u.val x)^n:ℝ) * B.J v x)=_
    ring
  apply B.J.injective;apply Lp.ext
  filter_upwards [g,r,B.val (u.actual d p) v] with x a1 a2 a3
  change Tendsto (fun i=>∑ n ∈ Finset.range (k i),B.J ((decay n d:ℂ) • B.act (u.piece n) v) x)
    atTop (𝓝 (B.J _ x)) at a2
  simp_rw [a1] at a2
  have z:=decay_sum d (1-u.val x)
  rw [sub_sub_cancel] at z
  rw [a3,←smul_eq_mul,Complex.coe_smul]
  exact tendsto_nhds_unique a2 ((z.smul_const (B.J v x)).tendsto_sum_nat.comp h.tendsto_atTop)

end Chart
end UV.Conversion
