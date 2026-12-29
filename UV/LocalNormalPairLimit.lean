import UV.LocalNormalPairForm

/-! Unrestricted finite coupling and all spin entries. The uniform constant is chosen before the cube, and the lower bound is for the unshifted Hamiltonian. -/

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
namespace Pair
variable (A:Pair L) (B:Region) (P:Depth) (j:Jet)
local notation "Z" => (S × Ω)
variable [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E] (g:ℂ)

variable [CompleteSpace W]
theorem small (d:P.δ<3/5):Small ι q (A.coupling P j g):=by
  refine ⟨fun B=>A.pairing B P j g,fun ε h=>?_⟩
  let a:=ε/2*A.m
  have p:0<a:=by unfold a;have :=A.positive;positivity
  have u:0≤‖g‖^2/a*j.sqScale P:=mul_nonneg (by positivity) (j.sqScale_pos P)
  obtain ⟨C,l,e⟩:=L.absorb P d u (half_pos h)
  refine ⟨C,l,fun B v=>(A.charge B P j g v p).trans ?_⟩
  have f:a*(A.m⁻¹*(q v v).re)=ε/2*(q v v).re:=by
    unfold a;rw [mul_assoc,mul_inv_cancel_left₀ A.positive.ne']
  rw [f]
  linarith only [e B v]

variable [CompleteSpace X]

theorem hamiltonian {I:Type} [Fintype I] (R:I→Pair L) (m:I→Jet) (c:I→ℂ) (d:P.δ<3/5):
    ∃ K:ℝ,0≤K ∧ ∀ B:Region,Stable ι q (fun x y=>∑ i,(R i).coupling P (m i) (c i) B x y)
      L.vac B.V K:=by
  have h:=small_sum Finset.univ _ L.free (fun i=>(R i).small P (m i) (c i) d)
  obtain ⟨C,p,e⟩:=h.2 (1/2) (by norm_num)
  refine ⟨1+C+2*0,by positivity,fun B=>finite_test L.free (h.1 B) L.unit
    B.xpos p le_rfl ?_ (by rw [L.ground,zero_mul])⟩
  intro x;simpa only [div_eq_inv_mul,mul_one] using e B x

end Pair
end UV.LocalNormal
