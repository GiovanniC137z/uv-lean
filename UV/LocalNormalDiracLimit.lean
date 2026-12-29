import UV.LocalNormalSine

/-! Semibounded form Hamiltonian of the Dirac, measured scalar and normal fields. The positive quartic belongs to the principal form. No small coupling condition or bounded-depth restriction is imposed. -/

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
namespace Dirac
variable (G:Dirac L) (P:Depth) (B:Region)
variable (R:H→H→ℂ)
variable (A:Probe L.chi η) (g y:ℝ)

variable [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace X] [CompleteSpace W]

theorem hamiltonian (d:P.δ<3/5) (h:∀ i j,conj (R j i)=R i j) {l:ℝ} (p:0≤l):
    ∃ K:ℝ,0≤K ∧ ∀ B:Region,Stable ι (A.base P B l) (G.interaction P R A g y B)
      L.vac B.V K:=by
  have a:=G.small P R A g y d h
  obtain ⟨C,i,e⟩:=a.2 (1/2) (by norm_num)
  have f:=mul_nonneg p (A.cpos P 2)
  refine ⟨1+C+2*(l*A.constant P 2),by positivity,fun B=>finite_test (A.principal P B p)
    (a.1 B) L.unit B.xpos i f ?_ ?_⟩
  · intro x
    refine (e B x).trans (add_le_add ?_ le_rfl)
    rw [Probe.base,Complex.add_re,Complex.re_ofReal_mul]
    linarith only [mul_nonneg p (A.quartic_pos P B x)]
  rw [Probe.base,Complex.add_re,Complex.re_ofReal_mul,L.ground,A.vacuum]
  ring_nf
  exact le_rfl

end Dirac
end UV.LocalNormal
