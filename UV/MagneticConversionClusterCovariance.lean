import UV.MagneticConversionClusterMass

/-! Measurability of the translated heat representation and a uniform bound at short distance. -/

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

theorem smooth_measurable (F:Field) {α:Type} [MeasurableSpace α] {s t:α→ℝ} {x:α→S}
    (a:Measurable s) (b:Measurable t) (c:Measurable x):
    Measurable (fun y=>smooth F.h (s y) (t y) (x y)):=by
  have e:=F.cont.measurable
  have h:Measurable (fun z:α × (S × S)=>F.h z.2.1*F.h z.2.2*
      heat (s z.1) (t z.1) (x z.1+z.2.1-z.2.2)):=by unfold heat;fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem massive_measurable (F:Field) {α:Type} [MeasurableSpace α] {t:α→ℝ} {x:α→S}
    (b:Measurable t) (c:Measurable x):Measurable (fun y=>massive F.M F.h (t y) (x y)):=by
  have h:Measurable (fun z:α × ℝ=>exp (-(F.M^2)*z.2)/z.2^2*smooth F.h z.2 (t z.1) (x z.1)):=
    Measurable.mul (by fun_prop) (smooth_measurable F measurable_snd
      (b.comp measurable_fst) (c.comp measurable_fst))
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi 0))).measurable

theorem near_bound {A:Cov ι} (a:Corr A) (i j:ι):|A i j|≤Fintype.card ι:=by
  have e (k l:ι):‖CFC.sqrt A k l‖≤1:=by
    rw [Real.norm_eq_abs]
    exact root_entry a.pos a.diag k l
  rw [←Real.norm_eq_abs,←root_squared a.pos,mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k:ι,(1:ℝ):=by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_one₀ (e _ _) (norm_nonneg _) (e _ _)
    _=_:=by simp

theorem Field.near (F:Field) (t:ℝ) (x:S):|massive F.M F.h t x|≤2:=by
  simpa [Field.cov] using near_bound (F.corr ![t,0] ![x,0]) 0 1


end Cluster
end UV.Conversion
