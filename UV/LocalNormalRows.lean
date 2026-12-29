import UV.LocalNormalPacket

/-! Spatial estimates on almost every Gaussian slice. L² admissibility is proved for the actual hole packets before the CAR identity is used. -/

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
variable [IsProbabilityMeasure η]

theorem row_ae:
    ∀ᵐ o ∂η,(∀ᵐ x ∂B.μ,Integrable (fun y=>L.packet B P j (x,o) y^2)) ∧
      Integrable (fun x=>L.row B P j (x,o)) B.μ ∧
      (∫ x,L.row B P j (x,o) ∂B.μ)≤j.sqScale P*∫ x,qcost P (L.chi x o) ∂B.μ:=by
  filter_upwards [(L.moment B (5*P.δ/3)).1.prod_left_ae] with o ho
  have m:Measurable (fun x=>L.chi x o):=L.chi_m measurable_id measurable_const
  obtain ⟨a,b⟩:=j.hs B P m ho
  refine ⟨?_,?_,?_⟩
  · filter_upwards [a.prod_right_ae] with x h
    have e:(fun y=>L.packet B P j (x,o) y^2)=
        B.set.indicator (fun y=>L.localKernel P j (x,o) y^2):=by
      funext y;by_cases k:y∈B.set <;> simp [packet,k]
    rw [e,integrable_indicator_iff B.measurable]
    exact h
  · simp_rw [row_eq]
    exact a.integral_prod_left
  simp_rw [row_eq]
  rw [integral_prod _ a] at b
  exact b

theorem packet_ae:
    ∀ᵐ z ∂B.μ.prod η,Integrable (fun y=>L.packet B P j z y^2):=by
  have h:MeasurableSet {z:S × Ω|Integrable (fun y=>L.packet B P j z y^2)}:=
    measurableSet_integrable ((L.packet_m B P j).pow_const (2:ℕ)).stronglyMeasurable
  let r:=fun z:S × Ω=>Integrable (fun y=>L.packet B P j z y^2)
  have t:∀ᵐ o ∂η,∀ᵐ x ∂B.μ,r (x,o):=by
    filter_upwards [L.row_ae B P j] with o a
    exact a.1
  have v:∀ᵐ x ∂B.μ,∀ᵐ o ∂η,r (x,o):=
    (Measure.ae_ae_comm (μ:=B.μ) (ν:=η) (p:=fun x o=>r (x,o)) h).mpr t
  exact (Measure.ae_prod_iff_ae_ae (μ:=B.μ) (ν:=η) (p:=r) h).mpr v

end Vacuum
end UV.LocalNormal
