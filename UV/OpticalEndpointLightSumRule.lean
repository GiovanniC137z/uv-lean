import UV.OpticalEndpointLightShell

/-! The two oscillator sum rules follow from completeness, the weak commutator equations and the magnetic multiplier. They retain the energy gaps of the interacting Hamiltonian. -/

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

include h
theorem momentum_entry (i:M.Modes):⟪M.P x,M.basis i⟫=
    (↑(M.freq μ i/M.k):ℂ)*M.entry x i:=by
  have z:=M.position h (M.eigen i)
  rw [M.basis_val] at z
  rw [entry,freq,Complex.ofReal_div,Complex.ofReal_sub,div_mul_eq_mul_div]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr M.pos.ne')).mpr
    ((mul_comm ..).trans z.symm)

theorem charge_entry (i:M.Modes):⟪M.stiffness x,M.basis i⟫=
    (M.freq μ i:ℂ)*⟪M.P x,M.basis i⟫:=by
  rw [←M.basis_val,M.force h (M.eigen i)];rfl

theorem cross_mass (i:M.Modes):
    (⟪M.Y x,M.basis i⟫*⟪M.basis i,M.P x⟫).re=M.mass μ x i:=by
  rw [←inner_conj_symm (M.basis i) (M.P x),M.momentum_entry h,map_mul,Complex.conj_ofReal,mul_left_comm]
  change (_*(M.entry x i*conj (M.entry x i))).re=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re];rfl

theorem mass_energy (i:M.Modes):
    M.k*(⟪M.stiffness x,M.basis i⟫*⟪M.basis i,M.P x⟫).re=(M.freq μ i)^2*M.mass μ x i:=by
  rw [M.charge_entry h,mul_assoc,Complex.re_ofReal_mul,←M.cross_mass h,
    M.momentum_entry h i,entry,mul_assoc,Complex.re_ofReal_mul]
  have l:=M.pos.ne'
  field_simp

include t
theorem unit_mass:HasSum (M.mass μ x) 1:=by
  have a:=Complex.reCLM.hasSum (M.basis.hasSum_inner_mul_inner (M.Y x) (M.P x))
  simp only [Complex.reCLM_apply,M.cross_mass h,M.commutator,t,one_pow] at a
  exact a

theorem mean:HasSum (fun i=>M.freq μ i^2*M.mass μ x i)
    (M.k^2+4*M.k*‖M.read x‖^2):=by
  have a:=(Complex.reCLM.hasSum (M.basis.hasSum_inner_mul_inner (M.stiffness x)
    (M.P x))).mul_left M.k
  simp only [Complex.reCLM_apply,M.mass_energy h,M.bill,t,one_pow] at a
  convert a using 1
  ring

end Mode

end UV.RadialLight
