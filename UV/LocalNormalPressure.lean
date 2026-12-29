import UV.LocalNormalJensen

/-! Uniform two-sided extensive bound on the logarithm, obtained from coercivity and the expectation of the actual core vacuum. The lower form bound holds for arbitrarily small regions as well. -/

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

def Stable (ι:D→ₗ[ℂ] X) (q b:D→D→ℂ) (v:D) (V K:ℝ):Prop:=
  ∃ s:ℝ,∃ c:Closed ι (shifted ι q b s),c.Hamiltonian s ∧
    (∀ z w,c.graph s z w→ -K*V*‖z‖^2≤⟪z,w⟫.re) ∧
    ∀ t:ℝ,0≤t→0<transfer c s t (ι v) ∧
      (1≤V→|log (transfer c s t (ι v))|≤t*K*V)

theorem finite_test {b:D→D→ℂ} (a:Principal ι q) (e:Pairing b)
    {v:D} (u:‖ι v‖=1) {V A B:ℝ} (p:0≤V) (g:0≤A) (l:0≤B)
    (h:∀ x,|(b x x).re|≤(q x x).re/2+A*V*‖ι x‖^2)
    (vac:(q v v).re≤B*V):Stable ι q b v V (1+A+2*B):=by
  let s:=1+A*V
  have z:Relative ι q b s:=by
    unfold s;rw [Relative,add_sub_cancel_left]
    exact ⟨le_add_of_nonneg_right (by positivity),h⟩
  have r:=perturb a z e
  have w:=r.close.hamiltonian s r
  refine ⟨s,r.close,w,fun x y j=>le_trans ?_ (w.2.2.2.2.2 _ _ j),fun t ht=>?_⟩
  · unfold s
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  obtain ⟨lo,hi⟩:=squeeze r.close r v u s ht
  have m:0<transfer r.close s t (ι v):=(exp_pos _).trans_le lo
  refine ⟨m,fun large=>abs_le.mpr ⟨?_,?_⟩⟩
  · have d:=h v
    rw [u,one_pow,mul_one] at d
    have y:=Real.log_le_log (exp_pos _) lo
    rw [log_exp,shifted_re,u,one_pow,mul_one,add_sub_cancel_right] at y
    have o:= (abs_le.mp d).2
    refine le_trans ?_ y
    rw [show -(t*(1+A+2*B)*V) = -t*((1+A+2*B)*V) by ring]
    exact mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)
  have y:=Real.log_le_log m hi
  rw [log_exp] at y
  refine y.trans ?_
  rw [mul_assoc]
  unfold s
  exact mul_le_mul_of_nonneg_left (by nlinarith) ht


end UV.LocalNormal
