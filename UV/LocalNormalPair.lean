import UV.LocalNormalWeightedRows

/-! Free particle removal in position coordinates and canonical creation of a hole in an L² packet. The free count inequality is m times the particle number component of the free energy. No form estimate on the hopping interaction enters the data. -/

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

structure Pair (L:Vacuum ι q F E W η) where
  m:ℝ
  positive:0<m
  remove:S × Ω→D→ₗ[ℂ] E
  meas:∀ v,Measurable (fun z=>remove z v)
  number:∀ v,Integrable (fun z=>‖remove z v‖^2) (volume.prod η) ∧
    m*(∫ z,‖remove z v‖^2 ∂volume.prod η)≤(q v v).re
  hole:(S→ℝ)→E→ₗ[ℂ] E
  destroy:(S→ℝ)→E→ₗ[ℂ] E
  car:∀ f:S→ℝ,Integrable (fun y=>f y^2)→∀ u:E,
    ‖hole f u‖^2+‖destroy f u‖^2=(∫ y,f y^2)*‖u‖^2
  packets:∀ f:S × Ω→S→ℝ,Measurable (Function.uncurry f)→∀ v,
    Measurable (fun z=>hole (f z) (L.J z.2 v))

namespace Pair
variable {L:Vacuum ι q F E W η}
variable (A:Pair L) (B:Region) (P:Depth) (j:Jet)
local notation "Z" => (S × Ω)

def send (z:Z):D→ₗ[ℂ] E:=(A.hole (L.packet B P j z)).comp (L.J z.2)
theorem send_m (v:D):Measurable (fun z=>A.send B P j z v):=A.packets _ (L.packet_m ..) _

variable [IsProbabilityMeasure η]
theorem remove_i (v:D):Integrable (fun z=>‖A.remove z v‖^2) (B.μ.prod η) ∧
    (∫ z,‖A.remove z v‖^2 ∂B.μ.prod η)≤A.m⁻¹*(q v v).re:=by
  have e:B.μ.prod η≤volume.prod η:=by
    rw [Region.μ,Measure.restrict_prod_eq_prod_univ];exact Measure.restrict_le_self
  obtain ⟨i,b⟩:=A.number v
  refine ⟨i.mono_measure e,(integral_mono_measure e (ae_of_all _ (fun _=>sq_nonneg _)) i).trans ?_⟩
  exact (le_inv_mul_iff₀ A.positive).mpr b

variable [BorelSpace E]
theorem send_i (v:D):Integrable (fun z=>‖A.send B P j z v‖^2) (B.μ.prod η) ∧
    (∫ z,‖A.send B P j z v‖^2 ∂B.μ.prod η)≤j.sqScale P*∫ z,L.Q P v z ∂B.μ.prod η:=by
  obtain ⟨i,b⟩:=L.row_cost B P j v
  have e:∀ᵐ z ∂B.μ.prod η,‖A.send B P j z v‖^2≤L.bill B P j v z:=by
    filter_upwards [L.packet_ae B P j] with z p
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (A.car (L.packet B P j z) p (L.J z.2 v))
  have l:Integrable (fun z=>‖A.send B P j z v‖^2) (B.μ.prod η):=by
    apply i.mono' ((A.send_m B P j v).norm.pow_const _).aestronglyMeasurable
    filter_upwards [e] with z t
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact t
  exact ⟨l,(integral_mono_ae l i e).trans b⟩

end Pair
end UV.LocalNormal
