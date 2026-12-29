import UV.LocalNormalPair
import UV.LocalNormalSmall

/-! The two terms in the hopping quadratic form are adjoints. The particle integral uses its number bound and the hole integral its exact endpoint packet estimate. -/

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

def entry (z:Z):D→D→ℂ:=both (A.remove z) (A.send B P j z) g
def coupling (P:Depth) (j:Jet) (g:ℂ) (B:Region):D→D→ℂ:=total (B.μ.prod η) (A.entry B P j g)

theorem entry_i (v u:D):Integrable (fun z=>A.entry B P j g z v u) (B.μ.prod η):=by
  have a:=A.remove_i B v
  have b:=A.remove_i B u
  have c:=A.send_i B P j v
  have d:=A.send_i B P j u
  exact ((product_i _ (A.meas _) (A.send_m ..) a.1 d.1).const_mul g).add''
    ((product_i _ (A.send_m ..) (A.meas _) c.1 b.1).const_mul (conj g))

theorem pairing:Pairing (A.coupling P j g B):=
  total_pair _ (fun _=>both_pair ..) (A.entry_i B P j g)

omit [SecondCountableTopology E] in
theorem charge (v:D) {a:ℝ} (p:0<a):|(A.coupling P j g B v v).re|≤
    a*(A.m⁻¹*(q v v).re)+((‖g‖^2/a)*j.sqScale P)*(∫ z,L.Q P v z ∂B.μ.prod η):=by
  obtain ⟨r,h⟩:=A.remove_i B v
  obtain ⟨s,t⟩:=A.send_i B P j v
  have z:=r.const_mul a
  have w:=s.const_mul (‖g‖^2/a)
  refine (total_le _ (f:=A.entry B P j g) v (z.add'' w) (fun x=>both_le _ _ g v p)).trans ?_
  rw [integral_add z w,integral_const_mul,integral_const_mul,mul_assoc (‖g‖^2/a)]
  exact add_le_add (mul_le_mul_of_nonneg_left h p.le)
    (mul_le_mul_of_nonneg_left t (by positivity))

end Pair
end UV.LocalNormal
