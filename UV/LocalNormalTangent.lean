import UV.OpticalEndpointFormPerturb
import UV.PauliFierzHeat
import UV.LocalNormalHeat

/-! A tangent-line estimate on the full range of the positive inverse. The energy measure here has mass equal to the squared norm and the tangent is independent of that mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm UV.PauliFierz.Spectral ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}

theorem tangent {t:ℝ} (_p:0≤t) (b y:ℝ):
    exp (-t*b)*((1+t*b)-t*y)≤exp (-t*y):=by
  rw [show -t*y = -t*b+(t*b-t*y) by ring,exp_add,show 1+t*b-t*y=t*b-t*y+1 by ring]
  exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

theorem law_total {A:X→L[ℂ] X} (a:IsSelfAdjoint A) (u:X) (d:DenseRange A):
    (energyLaw a u).real univ=‖A u‖^2:=by
  have b:=(law_test a u d (f:=fun _=>1) (g:=fun _=>1)
    measurable_const continuous_const (fun _ _ _=>rfl)).2
  rw [integral_const,smul_eq_mul,mul_one,cfc_const _ _ a,map_one,one_apply] at b
  exact b.trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)

theorem lower_graph {A:X→L[ℂ] X} (a:A.IsPositive) (u:X) (d:DenseRange A)
    {t:ℝ} (p:0≤t) (b:ℝ):
    exp (-t*b)*((1+t*b)*‖A u‖^2-t*⟪A u,u⟫.re)≤⟪A u,heat A t (A u)⟫.re:=by
  let l:=energyLaw a.isSelfAdjoint u
  obtain ⟨f,g⟩:=first a.isSelfAdjoint u d
  obtain ⟨h,j⟩:=law_heat a.isSelfAdjoint u a d p
  have w:Integrable (fun _=>1+t*b) l:=(law_test a.isSelfAdjoint u d
    (f:=fun _=>1+t*b) (g:=fun _=>1+t*b) measurable_const continuous_const (fun _ _ _=>rfl)).1
  have i:Integrable (fun y=>exp (-t*b)*((1+t*b)-t*y)) l:=
    (w.sub (f.const_mul t)).const_mul _
  have v:=integral_mono i h (tangent p b)
  rw [integral_const_mul,integral_sub w (f.const_mul t),integral_const,
    smul_eq_mul,integral_const_mul,g,j,mul_comm (l.real univ)] at v
  unfold l at v
  rwa [law_total _ _ d] at v


end UV.LocalNormal
