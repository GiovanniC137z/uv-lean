import UV.LocalNormalPhiMoment
import UV.LocalNormalDensity

/-! The two Gaussian fields are independent in the free vacuum before the random width is inserted. Integrating the actual vertex over its spatial region gives exactly one volume factor. -/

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
namespace Probe
local notation "Ga" => (gaussianReal 0 1)
local notation "Z" => (S × Ω)
variable (A:Probe L.chi η) (P:Depth) (B:Region)

def readout (z:Z):ℝ × ℝ:=(L.chi z.1 z.2,A.read z.1 (P.w (L.chi z.1 z.2)) z.2)
def phi (z:Z):ℝ:=sample A.mass P (A.readout P z)
def constant (n:ℕ):ℝ:=∫ z,sample A.mass P z^(2*n) ∂(Ga).prod Ga

theorem nonneg (n:ℕ) (z:Z):0≤A.phi P z^(2*n):=by rw [pow_mul];positivity

theorem cpos (n:ℕ):0≤A.constant P n:=by
  apply integral_nonneg;intro z;change 0≤sample A.mass P z^(2*n);rw [pow_mul];positivity

theorem phi_m:Measurable (A.phi P):=by
  have h:=L.chi_m (α:=Z) measurable_fst measurable_snd
  have b:Measurable P.w:=by unfold Depth.w;fun_prop
  exact (sample_m A.mass P).comp (h.prodMk (A.measurable.comp (measurable_fst.prodMk
    ((b.comp h).prodMk measurable_snd))))

variable [IsProbabilityMeasure η]
theorem integrated (n:ℕ):Integrable (fun z=>A.phi P z^(2*n)) (B.μ.prod η) ∧
    (∫ z,A.phi P z^(2*n) ∂B.μ.prod η)=B.V*A.constant P n:=by
  have k (x:S):MeasurePreserving (fun o=>A.readout P (x,o)) η ((Ga).prod Ga):=
    A.independent x P.w (by unfold Depth.w;fun_prop) P.w_pos
  have e (x:S):(∫ o,A.phi P (x,o)^(2*n) ∂η)=A.constant P n:=by
    rw [constant,←(k x).map_eq,integral_map (k x).measurable.aemeasurable
      ((sample_m A.mass P).pow_const _).aestronglyMeasurable]
    rfl
  have i:Integrable (fun z=>A.phi P z^(2*n)) (B.μ.prod η):=by
    apply (integrable_prod_iff ((A.phi_m P).pow_const _).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      exact (k x).integrable_comp_of_integrable (moment A.positive P n)
    simp only [Real.norm_of_nonneg (A.nonneg P n _),e]
    exact integrable_const _
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  simp only [e,integral_const,B.mass,smul_eq_mul]

end Probe
end UV.LocalNormal
