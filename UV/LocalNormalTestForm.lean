import UV.LocalNormalPressure

/-! Integration of pointwise Hermitian matrix elements and estimates with arbitrary real coefficients. Only absolute integrability of the actual entries is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm
variable {D α:Type} [AddCommGroup D] [Module ℂ D]
  [MeasurableSpace α] (ν:Measure α)

def total (f:α→D→D→ℂ) (u v:D):ℂ:=∫ z,f z u v ∂ν

theorem total_pair {f:α→D→D→ℂ} (a:∀ z,Pairing (f z))
    (h:∀ x y,Integrable (fun z=>f z x y) ν):Pairing (total ν f):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · simp only [total,←integral_conj,(a _).swap]
  · simp only [total,(a _).add,integral_add (h _ _) (h _ _)]
  simp only [total,(a _).scale,integral_const_mul]

omit [AddCommGroup D] [Module ℂ D] in
theorem total_le {f:α→D→D→ℂ} (v:D) {W:α→ℝ} (i:Integrable W ν)
    (b:∀ z,‖f z v v‖≤W z):
    |(total ν f v v).re|≤∫ z,W z ∂ν:=
  (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le i (ae_of_all _ b))

variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def both (r l:D→ₗ[ℂ] E) (g:ℂ) (x y:D):ℂ:=
  g*⟪r x,l y⟫+conj g*⟪l x,r y⟫

theorem both_pair (r l:D→ₗ[ℂ] E) (g:ℂ):Pairing (both r l g):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · simp only [both,map_add,map_mul,inner_conj_symm,starRingEnd_self_apply,add_comm]
  · simp only [both,map_add,inner_add_left];ring
  simp only [both,map_smul,inner_smul_left];ring

theorem both_le (r l:D→ₗ[ℂ] E) (g:ℂ) (x:D) {a:ℝ} (p:0<a):
    ‖both r l g x x‖≤a*‖r x‖^2+(‖g‖^2/a)*‖l x‖^2:=by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,norm_inner_symm (l x)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (norm_nonneg _))).trans ?_
  field_simp
  nlinarith only [sq_nonneg (a*‖r x‖-‖g‖*‖l x‖)]



variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem product_i {f g:α→E} (mf:Measurable f) (mg:Measurable g)
    (u:Integrable (fun z=>‖f z‖^2) ν) (v:Integrable (fun z=>‖g z‖^2) ν):
    Integrable (fun z=>⟪f z,g z⟫) ν:=by
  refine (u.add'' v).mono' (mf.aestronglyMeasurable.inner mg.aestronglyMeasurable) ?_
  filter_upwards with z
  exact (norm_inner_le_norm ..).trans (by nlinarith [sq_nonneg (‖f z‖-‖g z‖)])

end UV.LocalNormal
