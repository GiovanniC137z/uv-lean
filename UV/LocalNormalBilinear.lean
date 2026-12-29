import UV.LocalNormalDirac
import UV.LocalNormalTestForm

/-! The full spin bilinear at a single local depth, allowing any fixed Hermitian spin matrix. -/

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

def bilinear (z:Z) (x y:D):ℂ:=∑ i,∑ j,R i j*⟪G.atVertex P z i x,G.atVertex P z j y⟫
def amount:ℝ:=∑ i,∑ j,‖R i j‖

theorem amount_nn:0≤amount R:=Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _

theorem bilinear_pair (h:∀ i j,conj (R j i)=R i j) (z:Z):Pairing (G.bilinear P R z):=by
  refine ⟨fun x y=>?_,fun x y w=>?_,fun x y c=>?_⟩
  · simp only [bilinear,map_sum,map_mul,inner_conj_symm,h]
    exact Finset.sum_comm
  · simp only [bilinear,map_add,inner_add_left,mul_add,Finset.sum_add_distrib]
  simp only [bilinear,map_smul,inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intros;ring

theorem bound (z:Z) (x:D):
    ‖G.bilinear P R z x x‖≤amount R*(Jet.scalar.sqScale P*L.Q P x z):=by
  rw [amount,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _=>?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _=>?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_inner_le_norm ..).trans ?_
  nlinarith only [G.point P z i x,G.point P z j x,sq_nonneg
    (‖G.atVertex P z i x‖-‖G.atVertex P z j x‖)]

variable [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E]
theorem bilinear_i (x y:D):
    Integrable (fun z=>G.bilinear P R z x y) (B.μ.prod η):=by
  apply integrable_finset_sum;intro i _
  apply integrable_finset_sum;intro j _
  exact (product_i _ (G.vertex_m P i x) (G.vertex_m P j y)
    (G.vertex_i P B i x) (G.vertex_i P B j y)).const_mul _

end Dirac
end UV.LocalNormal
