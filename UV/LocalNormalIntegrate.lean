import UV.LocalNormalHopping

/-! Closure under uniform weighted integration of heat parameters, with the same estimate for the difference in normal samples. The free propagator weights can depend on the time difference. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {ι α β:Type} [Fintype ι] [MeasurableSpace β] {μ:Measure β} [SFinite μ]
variable {f:α × β→Sample ι→ℂ} {w:α→β→ℂ} {W:β→ℝ}

theorem tame_integral (h:Tame f) (pos:∀ b,0≤W b) (wi:Integrable W μ)
    (wm:∀ a,Measurable (w a)) (e:∀ a b,‖w a b‖≤W b)
    (m:∀ a,Measurable (fun p:Sample ι × β=>f (a,p.2) p.1)):
    Tame (fun a x=>∫ b,w a b*f (a,b) x ∂μ):=by
  obtain ⟨_,C,k,p,q⟩:=h
  have l (a:α):Measurable (fun z:Sample ι × β=>w a z.2*f (a,z.2) z.1):=
    ((wm a).comp measurable_snd).mul (m a)
  refine ⟨fun a=>(l a).stronglyMeasurable.integral_prod_right'.measurable,
    (∫ b,W b ∂μ)*C,k,mul_nonneg (integral_nonneg pos) p,fun a r g x ux=>?_⟩
  have d (y:Sample ι) (hy:‖y‖≤r) (b:β):‖w a b*f (a,b) y‖≤W b*(C*(1+r)^k):=by
    rw [norm_mul]
    exact mul_le_mul (e _ _) (q _ _ g _ hy).1 (norm_nonneg _) (pos b)
  have i (y:Sample ι) (hy:‖y‖≤r):Integrable (fun b=>w a b*f (a,b) y) μ:=
    (wi.mul_const _).mono' ((l a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (d y hy))
  rw [mul_assoc]
  refine ⟨(norm_integral_le_of_norm_le (wi.mul_const _) (Eventually.of_forall
    (d _ ux))).trans_eq (integral_mul_const ..),fun y uy=>?_⟩
  rw [←integral_sub (i x ux) (i y uy),mul_assoc (∫ b,W b ∂μ),←integral_mul_const]
  apply norm_integral_le_of_norm_le (wi.mul_const _)
  filter_upwards with b
  rw [←mul_sub,norm_mul]
  exact mul_le_mul (e _ _) ((q _ _ g _ ux).2 y uy) (norm_nonneg _) (pos b)


end UV.LocalNormal
