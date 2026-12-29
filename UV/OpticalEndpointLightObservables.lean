import UV.OpticalEndpointLightCovariance

/-! The scalar inequalities refer to the Euclidean cosine integral. Its integrability follows also from the strictly positive Stieltjes lower bound. The spectral weight is 2E times the squared coordinate matrix element. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)
variable [CompleteSpace V] [CompleteSpace Z]
open Resolution
variable {μ:ℝ} {x:M.D} (h:M.Wave μ x) (t:‖M.base x‖=1)
variable (f:M.Bottom μ)
open UV.RadialPhoton

def Features (R e:ℝ) (μ:ℝ) (x:M.D):Prop:=
  let ρ:=M.law μ x
  (∀ ν:ℝ,ν≠0→
    IntegrableOn (fun s=>cos (ν*s)*M.covariance μ x s) (Ioi 0) ∧
    M.response μ x ν=photonTransform ρ (ν^2) ∧
    1/(ν^2+(1+e^2*depthDelta R M.k)*M.k^2)≤M.response μ x ν ∧
    M.response μ x ν≤1/(ν^2+M.k^2)) ∧
  ρ univ=1 ∧ (∀ᵐ s ∂ρ,M.k^2≤s) ∧
  (∀ ε:ℝ,0<ε→ρ.real {s|ε≤|s/M.k^2-1|}≤(2+ε)*e^2*depthDelta R M.k/ε^2)

theorem spectral_weight (μ:ℝ) (x:M.D) (i:M.Modes):
    M.mass μ x i=2*M.freq μ i*‖⟪M.coordinate x,M.basis i⟫‖^2:=by
  have k:=M.pos
  rw [coordinate,inner_smul_left,norm_mul,RCLike.norm_conj,norm_div,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,one_div,inv_pow,
    sq_sqrt (by positivity),mass,intensity,entry]
  field_simp

include h t f
theorem features {e R:ℝ} (a:4*‖M.read x‖^2≤e^2*M.k*depthDelta R M.k):
    M.Features R e μ x:=by
  obtain ⟨s,_,_,m,_⟩:=M.unit_speed h t f a zero_lt_one
  refine ⟨?_,m,Atoms.above _ _ (M.above h f),fun _ p=>(M.unit_speed h t f a p).2.2.2.2⟩
  intro ν z
  have g:=s (ν^2) (sq_pos_of_ne_zero z)
  have l:=M.stieltjes h t f ν z
  rw [←l] at g
  refine ⟨?_,l,by rw [one_div];exact g.1,by rw [one_div];exact g.2⟩
  have c:0<M.response μ x ν:=lt_of_lt_of_le (by unfold depthDelta;positivity) g.1
  apply Integrable.of_integral_ne_zero
  intro n
  rw [response,n,mul_zero] at c
  exact (lt_irrefl _) c

end Mode

end UV.RadialLight
