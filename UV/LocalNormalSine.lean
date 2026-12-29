import UV.LocalNormalBilinear
import UV.LocalNormalQuarticPrincipal
import UV.LocalNormalSmall

/-! The sine interaction uses the same random width for the Poisson packet and for its coefficient, at all real couplings. Its relative-form estimate is uniform even in the real sine argument. -/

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

def phase (z:Z):ℝ:=g*sin (y*P.w (L.chi z.1 z.2)*A.phi P z)
def potential (z:Z) (x v:D):ℂ:=(phase P A g y z:ℂ)*G.bilinear P R z x v
def interaction (R:H→H→ℂ) (A:Probe L.chi η) (g y:ℝ) (B:Region):D→D→ℂ:=
  total (B.μ.prod η) (G.potential P R A g y)

theorem phase_le (z:Z):‖(phase P A g y z:ℂ)‖≤|g|:=by
  rw [Complex.norm_real,Real.norm_eq_abs,phase,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem phase_m:Measurable (phase P A g y):=by
  have a:Measurable P.w:=by unfold Depth.w;fun_prop
  have b:=L.chi_m (α:=Z) measurable_fst measurable_snd
  have c:=A.phi_m P
  unfold phase;fun_prop

variable [IsProbabilityMeasure η] [BorelSpace E] [SecondCountableTopology E]
theorem potential_i (x v:D):
    Integrable (fun z=>G.potential P R A g y z x v) (B.μ.prod η):=by
  have i:=G.bilinear_i P B R x v
  refine (i.norm.const_mul |g|).mono'
    ((Complex.measurable_ofReal.comp (phase_m P A g y)).aestronglyMeasurable.mul i.1) ?_
  filter_upwards with z
  rw [potential,norm_mul]
  exact mul_le_mul_of_nonneg_right (phase_le ..) (norm_nonneg _)

theorem potential_pair (h:∀ i j,conj (R j i)=R i j):
    Pairing (G.interaction P R A g y B):=
  total_pair _ (fun z=>(G.bilinear_pair P R h z).times _) (G.potential_i P B R A g y)

variable [CompleteSpace W]

theorem small (d:P.δ<3/5) (h:∀ i j,conj (R j i)=R i j):Small ι q (G.interaction P R A g y):=by
  refine ⟨fun B=>G.potential_pair P B R A g y h,fun ε b=>?_⟩
  let K:=|g| *amount R*Jet.scalar.sqScale P
  have t:0≤K:=mul_nonneg (mul_nonneg (abs_nonneg _) (amount_nn _)) (Jet.scalar.sqScale_pos P)
  obtain ⟨C,l,r⟩:=L.absorb P d t b
  refine ⟨C,l,fun B v=>le_trans ?_ (r B v)⟩
  rw [←integral_const_mul]
  apply total_le _ (f:=G.potential P R A g y) v ((L.Q_i B P v).const_mul K)
  intro z
  rw [potential,norm_mul]
  refine (mul_le_mul (phase_le ..) (G.bound P R z v) (norm_nonneg _) (abs_nonneg _)).trans_eq ?_
  unfold K;ring

end Dirac
end UV.LocalNormal
