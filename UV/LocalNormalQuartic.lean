import UV.LocalNormalPhi
import UV.LocalNormalTestForm
import UV.MagneticConversionSize

/-! Multiplication by the fourth power maps each bounded test to L² by the eighth moment. Unsubtracted vacuum contractions are retained. -/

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
variable [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E]

def plain (L:Vacuum ι q F E W η) (v:D) (z:Z):E:=L.J z.2 v
def target (v:D) (z:Z):E:=((A.phi P z^4:ℝ):ℂ) • L.J z.2 v
def density (z:Z) (x y:D):ℂ:=⟪L.J z.2 x,A.target P y z⟫
def quartic (x y:D):ℂ:=total (B.μ.prod η) (A.density P) x y

theorem plain_lp (L:Vacuum ι q F E W η) (v:D):
    MemLp (plain L v) 2 (B.μ.prod η):=
  (memLp_two_iff_integrable_sq_norm ((L.meas v).comp measurable_snd).aestronglyMeasurable).mpr
    (L.dens_i B v)

theorem target_lp (v:D):MemLp (A.target P v) 2 (B.μ.prod η):=by
  have m:Measurable (A.target P v):=(Complex.measurable_ofReal.comp
    ((A.phi_m P).pow_const _)).smul ((L.meas v).comp measurable_snd)
  obtain ⟨C,h,e⟩:=L.cylindrical v
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  refine ((A.integrated P B 4).1.mul_const (C^2)).mono' (m.norm.pow_const _).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _),target,norm_smul,Complex.norm_real,mul_pow,
    Real.norm_of_nonneg (by positivity),←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (e _) 2)
    (A.nonneg P 4 z)

theorem density_i (x y:D):
    Integrable (fun z=>A.density P z x y) (B.μ.prod η):=by
  have a:=plain_lp B L x
  have b:=A.target_lp P B y
  exact (a.norm.integrable_mul b.norm).mono' (a.1.inner b.1)
    (ae_of_all _ (fun _=>norm_inner_le_norm ..))

omit [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E] in
theorem pairing (z:Z):Pairing (A.density P z):=by
  refine ⟨fun x y=>?_,fun x y w=>?_,fun x y c=>?_⟩
  · simp only [density,target,inner_smul_right,map_mul,inner_conj_symm,Complex.conj_ofReal]
  · rw [density,map_add,inner_add_left];rfl
  rw [density,map_smul,inner_smul_left];rfl

theorem quartic_pair:Pairing (A.quartic P B):=
  total_pair _ (A.pairing P) (A.density_i P B)

end Probe
end UV.LocalNormal
