import UV.MagneticConversionProbe

/-! The source matrix element is bounded by an absolutely summable series. The normal measurement is placed on the source side before the Fourier estimate. -/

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
variable {α:Type} [MeasurableSpace α] {ν:Measure α} [SFinite ν]
local notation "π₀" => mom.prod ν
namespace Channel
variable (D:Channel ν) (B:Chart μ η) (u:Ratio Λ)


variable [SecondCountableTopology (Lp ℂ 2 μ)]
def factor (L:ℝ):=L*(D.C*6^5)*size ν D.b

theorem charged_term (F:Free μ) {f:S×α→X} (h:MemLp f 2 π₀)
    {g:S→X} (a:MemLp g 2 volume) (n:ℕ) {L:ℝ} (l:0≤L)
    (q:size volume (fun c=>B.act (u.piece n) (g c))≤L*fee n):
    Integrable (fun c=>⟪g c,D.part B u F n f c⟫) volume ∧
    (∫ c,‖⟪g c,D.part B u F n f c⟫‖)≤(fee n*cost n)*D.factor L*size π₀ f:=by
  have w:=D.poly n f
  have k:Integrable (D.column n f) mom:=(w.data h).1.integral_prod_left
  have t:=size_back F k (w.col h).1
  have z:=spatial_cs (a.continuousLinearMap_comp (B.act (u.piece n))) t.1
  simp only [part,B.swap]
  refine ⟨z.1,z.2.trans ?_⟩
  rw [t.2]
  refine (mul_le_mul q (w.col h).2 (size_nn ..) (mul_nonneg l (fee_pos _).le)).trans_eq ?_
  unfold factor;ring

theorem charged (F:Free μ) {g:S→X} (a:MemLp g 2 volume) {L:ℝ} (l:0≤L)
    (q:∀ n,size volume (fun c=>B.act (u.piece n) (g c))≤L*fee n)
    {f:S×α→X} (h:D.packet f):
    ‖pair g (fun c=>D.readout B u (slide F c f))‖≤
      (∑' n,fee n*cost n)*D.factor L*size π₀ f:=by
  have k n:=D.charged_term B u F h.1 a n l (q n)
  have t:=((bill.hasSum.mul_right (D.factor L)).mul_right (size π₀ f))
  have j:=hasSum_integral_of_summable_integral_norm (fun n=>(k n).1)
    (Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) (fun n=>(k n).2) t.summable)
  have e (c:S):(∑' n,⟪g c,D.part B u F n f c⟫)=⟪g c,D.readout B u (slide F c f)⟫:=
    ((innerSL ℂ (g c)).hasSum (D.spatial_sum B u F h c)).tsum_eq
  simp_rw [e] at j
  exact j.norm_le_of_bounded t (fun n=>(norm_integral_le_integral_norm _).trans (k n).2)


end Channel
end UV.Conversion
