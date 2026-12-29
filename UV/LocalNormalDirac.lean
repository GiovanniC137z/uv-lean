import UV.LocalNormalAbsorb
import UV.LocalNormalHeatScaling

/-! Position-space components of the free canonical spinor. At any positive width the equal-time CAR contains the squared L² norm of the literal displaced Gaussian. No normal ordering is applied. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm ProbabilityTheory
variable {D X E W Ω:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [MeasurableSpace Ω] {η:Measure Ω}
  {F:NormalField} {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
variable {L:Vacuum ι q F E W η}
local notation "Z" => (S × Ω)
local notation "H" => Fin 4

structure Dirac (L:Vacuum ι q F E W η) where
  field:H→S→ℝ→E→ₗ[ℂ] E
  adj:H→S→ℝ→E→ₗ[ℂ] E
  car:∀ i c a,0<a→∀ v:E,‖field i c a v‖^2+‖adj i c a v‖^2=
    (∫ z,Jet.scalar.K z (a^2)^2)*‖v‖^2
  regular:∀ i (a:Z→ℝ),Measurable a→(∀ z,0<a z)→∀ v,
    Measurable (fun z=>field i z.1 (a z) (L.J z.2 v))

namespace Dirac
variable (G:Dirac L) (P:Depth) (B:Region)

def atVertex (z:Z) (i:H):D→ₗ[ℂ] E:=
  (G.field i z.1 (P.w (L.chi z.1 z.2))).comp (L.J z.2)

theorem vertex_m (i:H) (v:D):Measurable (fun z=>G.atVertex P z i v):=by
  have a:Measurable P.w:=by unfold Depth.w;fun_prop
  exact G.regular _ _ (a.comp (L.chi_m measurable_fst measurable_snd)) (fun _=>P.w_pos _) _

theorem point (z:Z) (i:H) (v:D):
    ‖G.atVertex P z i v‖^2≤Jet.scalar.sqScale P*L.Q P v z:=by
  let a:=P.w (L.chi z.1 z.2)
  have e:=G.car i z.1 a (P.w_pos _) (L.J z.2 v)
  refine ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq e).trans ?_
  rw [Vacuum.Q,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (Jet.scalar.sqScale_le P _) (sq_nonneg _)

variable [IsProbabilityMeasure η] [BorelSpace E]
theorem vertex_i (i:H) (v:D):
    Integrable (fun z=>‖G.atVertex P z i v‖^2) (B.μ.prod η):=by
  apply ((L.Q_i B P v).const_mul (Jet.scalar.sqScale P)).mono'
    ((G.vertex_m P i v).norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact G.point P z i v

end Dirac
end UV.LocalNormal
