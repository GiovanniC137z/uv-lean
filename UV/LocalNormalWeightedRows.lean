import UV.LocalNormalRows

/-! Hilbert–Schmidt bound weighted by arbitrary test vectors in the Gaussian chart. No independence of the vector and the local width is used. -/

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
namespace Vacuum
variable (L:Vacuum ι q F E W η)
variable (B:Region)
variable (P:Depth) (j:Jet)
variable [IsProbabilityMeasure η] [BorelSpace E]

def bill (v:D) (z:S × Ω):ℝ:=L.row B P j z*L.dens v z

theorem row_cost (v:D):Integrable (L.bill B P j v) (B.μ.prod η) ∧
    (∫ z,L.bill B P j v z ∂B.μ.prod η)≤j.sqScale P*∫ z,L.Q P v z ∂B.μ.prod η:=by
  have m:Measurable (L.bill B P j v):=(L.row_m B P j).mul
    (((L.meas v).comp measurable_snd).norm.pow_const _)
  have a:=L.Q_i B P v
  have r (z:S × Ω):0≤L.bill B P j v z:=mul_nonneg (L.row_nn ..) (sq_nonneg _)
  have e:∀ᵐ o ∂η,(∫ x,L.bill B P j v (x,o) ∂B.μ)≤
      j.sqScale P*(∫ x,L.Q P v (x,o) ∂B.μ):=by
    filter_upwards [L.row_ae B P j] with o h
    simp only [bill,dens,Q,integral_mul_const]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.2.2 (sq_nonneg _)
  have i:Integrable (L.bill B P j v) (B.μ.prod η):=by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [L.row_ae B P j] with o h
      exact h.2.1.mul_const (‖L.J o v‖^2)
    simp only [Real.norm_of_nonneg (r _)]
    refine (a.integral_prod_right.const_mul (j.sqScale P)).mono'
      m.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [e] with o h
    rw [Real.norm_of_nonneg (integral_nonneg (fun x=>r (x,o)))]
    exact h
  refine ⟨i,?_⟩
  rw [integral_prod_symm _ i,integral_prod_symm _ a,←integral_const_mul]
  exact integral_mono_ae i.integral_prod_right (a.integral_prod_right.const_mul _) e

end Vacuum
end UV.LocalNormal
