import UV.LocalNormalQuartic

/-! The quartic is positive on the dense core, has physical-norm bounded columns there and has exactly extensive vacuum expectation. -/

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

theorem quartic_re (x:D):(A.quartic P B x x).re=
    ∫ z,A.phi P z^4*‖L.J z.2 x‖^2 ∂B.μ.prod η:=by
  rw [quartic,total,←Complex.reCLM_apply,←Complex.reCLM.integral_comp_comm (A.density_i P B x x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.reCLM_apply,density,target,inner_smul_right,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem quartic_pos (x:D):0≤(A.quartic P B x x).re:=by
  rw [quartic_re]
  exact integral_nonneg fun _=>by positivity

theorem vacuum:(A.quartic P B L.vac L.vac).re=B.V*A.constant P 2:=by
  rw [quartic_re]
  simp only [L.constant,one_pow,mul_one]
  exact (A.integrated P B 2).2

theorem column (y:D):∃ C:ℝ,∀ x:D,(A.quartic P B x y).re≤C*‖ι x‖:=by
  refine ⟨√B.V*size (B.μ.prod η) (A.target P y),fun x=>?_⟩
  have h:=plain_lp B L x
  have b:=A.target_lp P B y
  refine (Complex.re_le_norm _).trans ((norm_integral_le_of_norm_le
    (h.norm.integrable_mul b.norm) (ae_of_all _ fun z=>norm_inner_le_norm ..)).trans
    ((size_cs h b).trans_eq ?_))
  have u:size (B.μ.prod η) (plain L x)=√B.V*‖ι x‖:=by
    change √(∫ z,L.dens x z ∂B.μ.prod η)=_
    rw [L.dens_mass,sqrt_mul B.xpos,sqrt_sq (norm_nonneg _)]
  rw [u];ring

def base (l:ℝ) (x y:D):ℂ:=q x y+(l:ℂ)*A.quartic P B x y

theorem principal {l:ℝ} (p:0≤l):Principal ι (A.base P B l):=by
  refine ⟨L.free.toPairing.plus ((A.quartic_pair P B).times l),
    L.free.faithful,L.free.total,fun x=>?_,fun y=>?_⟩
  · rw [base,Complex.add_re,Complex.re_ofReal_mul]
    exact add_nonneg (L.free.nn x) (mul_nonneg p (A.quartic_pos P B x))
  obtain ⟨C,k⟩:=L.free.column y
  obtain ⟨G,r⟩:=A.column P B y
  refine ⟨C+l*G,fun x=>?_⟩
  rw [base,Complex.add_re,Complex.re_ofReal_mul,add_mul,mul_assoc]
  exact add_le_add (k x) (mul_le_mul_of_nonneg_left (r x) p)

end Probe
end UV.LocalNormal
