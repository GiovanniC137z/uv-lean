import UV.LocalNormalOrders
import UV.LocalNormalPairLimit
import UV.LocalNormalDiracLimit

/-! Extensive coefficients with moving local normal measurements. Both operator assertions use the same measured-depth law as the connected estimates. The two free matter representations are independent choices. -/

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
  [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [MeasurableSpace Ω] {η:Measure Ω}
  {F:NormalField} {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
variable [IsProbabilityMeasure η] [CompleteSpace X] [CompleteSpace W]

theorem replacement_local_normal_uv (P:Depth) (d:P.δ<3/5) (L:Vacuum ι q F E W η):
    (∀ {I:Type} [Fintype I] (R:I→Pair L) (j:I→Jet) (c:I→ℂ),
      ∃ K:ℝ,0≤K ∧ ∀ B:Region,
        Stable ι q (fun x y=>∑ i,(R i).coupling P (j i) (c i) B x y) L.vac B.V K) ∧
    (∀ (G:Dirac L) (A:Probe L.chi η) (R:Fin 4→Fin 4→ℂ),
      (∀ i j,conj (R j i)=R i j)→∀ g y l:ℝ,0≤l→
      ∃ K:ℝ,0≤K ∧ ∀ B:Region,Stable ι (A.base P B l)
        (G.interaction P R A g y B) L.vac B.V K) ∧
    ∀ (T:ℝ) {n:ℕ} {I:Type} (s:Finset I) (G:I→Diagram n) (c:I→ℂ),
      Extends (times T (n+1)) (fun z=>∑ i∈s,c i*Diagram.term P F (G i) z):=by
  refine ⟨?_,fun G A R h g y l p=>G.hamiltonian P R A g y d h p,
    fun T _ _ s G c=>Diagram.order P F T s G c⟩
  intro I _ R j c
  exact Pair.hamiltonian P R j c d


end UV.LocalNormal
