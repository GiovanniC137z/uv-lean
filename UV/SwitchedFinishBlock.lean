import UV.SwitchedFinishDisplays
import UV.MassTowerGap
import UV.OpticalCurrentCone
/-! Transverse midpoint vertex and the spin trace in the two exact
frozen bands. The incoming and outgoing spatial terms have opposite signs. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open UV.OpticalCurrentCone
open Matrix

theorem measured_midpoint_vertex (P:Three) (u:UnitVector Three)
    (ortho:inner ℝ P u.val=0) (τ a g v:ℝ) :
    (g*v*exp (-(a*‖P‖))) • (∫ s in (0:ℝ)..1,
      mark τ u ((-(1/2:ℝ)) • P+s • P)) =
    (g*v*exp (-(a*‖P‖)) * ∫ s in (0:ℝ)..1,
      exp (-(τ*(s-1/2)^2*‖P‖^2))) • u.val := by
  have eq (s:ℝ) : mark τ u ((-(1/2:ℝ)) • P+s • P) =
      exp (-(τ*(s-1/2)^2*‖P‖^2)) • u.val := by
    rw [←add_smul,show -(1/2:ℝ)+s=s-1/2 by ring,mark,real_inner_smul_left,ortho,
      mul_zero,mul_zero,zero_smul,sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
  simp_rw [eq]
  rw [intervalIntegral.integral_smul_const,←MulAction.mul_smul]

private abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

private theorem anticommute_trace (X U:Spin) (u:U*U=1) (h:U*X=-(X*U)) : trace X=0 := by
  have he := Matrix.trace_mul_comm U (X*U)
  rw [←mul_assoc,h,neg_mul,mul_assoc,u,mul_one,trace_neg] at he
  linear_combination (-1/2:ℂ)*he

/-- A and B are the normalized mass and momentum terms of the symbol.
The only spin input is the Clifford relations with the unit transverse
matrix U and the scalar squares. -/
theorem midpoint_spin_trace (A B U:Spin) (u:U*U=1)
    (a:U*A=-(A*U)) (b:U*B=-(B*U)) {E w:ℝ} (he:0<E)
    (aa:A*A=((E:ℂ)^2/((E:ℂ)^2+(w:ℂ)^2)) • (1:Spin))
    (bb:B*B=((w:ℂ)^2/((E:ℂ)^2+(w:ℂ)^2)) • (1:Spin)) :
    let P := (1/2:ℂ) • (1+A+B)
    let Q := (1/2:ℂ) • (1-(A-B))
    trace (P*U*Q*U) = 2*(E:ℂ)^2/((E:ℂ)^2+(w:ℂ)^2) := by
  intro P Q
  have h : U*(1-(A-B))*U=1+A-B := by
    rw [mul_sub,mul_one,mul_sub,a,b,sub_mul,u,sub_mul,neg_mul,neg_mul,
      mul_assoc A,mul_assoc B,u,mul_one,mul_one]
    abel
  have eq : (1+A+B)*(1+A-B)=1+A+A+A*A-B*B+(B*A-A*B) := by noncomm_ring
  have nz : (E:ℂ)^2+(w:ℂ)^2≠0 := by
    exact_mod_cast (by positivity : E^2+w^2≠0)
  unfold P Q
  simp only [smul_mul_assoc,mul_smul_comm]
  rw [mul_assoc (1+A+B),mul_assoc (1+A+B),h,eq,
    trace_smul,trace_smul,trace_add,trace_sub,trace_add,trace_add,trace_add,trace_sub,
    anticommute_trace A U u a,aa,bb,trace_smul,trace_smul,Matrix.trace_mul_comm A B,
    trace_one]
  norm_num
  field_simp
  ring

theorem shifted_pair_cone (P k:Spatial) {m E δ Δ:ℝ} (hm:0<m)
    (cost:δ≤Δ) (levels:UV.MassTower.energy m k+UV.MassTower.energy m (P-k)+Δ≤E) :
    sqrt (‖P‖^2+4*m^2)+δ≤E := by
  have h := (UV.MassTower.pair_threshold P hm hm).2 ⟨k,rfl⟩
  unfold UV.MassTower.energy UV.RevisionPairThreshold.massiveEnergy at h
  rw [show (m+m)^2=4*m^2 by ring] at h
  exact (add_le_add h cost).trans levels

/-- Inclusion and exclusion of two independent endpoint phase twists. -/
theorem two_twist_difference (f h x y:ℝ) (K:ℂ) :
    let u:=Complex.exp (↑(f-x)*Complex.I)
    let v:=Complex.exp (↑(h-y)*Complex.I)
    K-u*K-v*K+Complex.exp (↑((f+h)-(x+y))*Complex.I)*K=(1-u)*(1-v)*K := by
  intro u v
  rw [show (f+h)-(x+y)=f-x+(h-y) by ring,Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold u v;ring

end UV.ClosedReturn
