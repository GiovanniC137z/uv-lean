import UV.LocalNormalMixture

/-! Joint absolute integrability of the heat mass shell and the differentiated heat mass shell in physical space and the extra parameters. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

def part (j:Jet) (m d t:ℝ) (r:R) (z:S):ℂ:=
  (rate m d r:ℂ)*(j.K z (t+shift d r):ℂ)

theorem part_i (j:Jet) {m t:ℝ} (p:0<m) (h:0<t) (d:ℝ):
    Integrable (Function.uncurry (part j m d t)) (c.measure.prod volume):=by
  obtain ⟨W,_,wi,e⟩:=c.major p (4+1)
  have b:Measurable (Function.uncurry (part j m d t)):=by
    dsimp only [Function.uncurry,part]
    apply Measurable.mul
    · unfold rate shift;fun_prop
    exact Complex.measurable_ofReal.comp (j.measurable_K measurable_snd (by unfold shift;fun_prop))
  refine by_weight b (wi.mul_const (Jet.H 4*(1+t)^5*(1+t⁻¹)^4)) ?_
  intro r z
  have f:=Jet.Hpos 4
  have n:=pos d r
  have l:0≤rate m d r:=(exp_pos _).le
  have v:=j.lift_control 4 (shift d r) z h le_rfl
  have u:‖j.liftK 4 (shift d r) z t‖≤Jet.H 4*(1+t)^(4+1)*(1+t⁻¹)^4:=
    (le_add_of_nonneg_right (norm_nonneg _)).trans v
  rw [Jet.liftK,abs_of_nonneg n,norm_mul,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at u
  dsimp only [Function.uncurry,part]
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg l,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left u l).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (e d r)
    (by positivity:0≤Jet.H 4*(1+t)^5*(1+t⁻¹)^4))
  ring

end Clock
end UV.LocalNormal
