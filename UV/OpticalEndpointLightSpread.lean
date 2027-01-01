import UV.OpticalEndpointLightSpeed

/-! A single positive squared carrier frequency would make every nonzero oscillator component a stiffness eigenvector in the remaining coordinates. Completeness eliminates any such transition for a multiplication operator without level atoms. -/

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

def forceMap (v:Z):Z:=(M.k:ℂ) • ((M.k:ℂ) • v+(4:ℂ) • M.B v)
def continuous_stiffness:Prop:=∀ r:ℝ,∀ v:Z,M.forceMap v=(r:ℂ) • v→v=0
include h
theorem gap2_entry (i:M.Modes):
    (M.k:ℂ)*⟪M.stiffness x,M.basis i⟫=(M.gap2 μ i:ℂ)*M.entry x i:=by
  rw [M.charge_entry h,M.momentum_entry h,gap2,Complex.ofReal_pow,Complex.ofReal_div]
  have p:=Complex.ofReal_ne_zero.mpr M.pos.ne'
  field_simp

include f
theorem active (i:M.Modes) (p:M.entry x i≠0):0<M.mass μ x i:=by
  have g:M.k≤M.freq μ i:=le_of_not_gt fun q=>p (M.threshold f h i q)
  exact mul_pos (div_pos (M.pos.trans_le g) M.pos) (sq_pos_of_pos (norm_pos_iff.mpr p))
theorem one_level (s:ℝ) (r:∀ i,0<M.mass μ x i→M.gap2 μ i=s):
    (M.k:ℂ) • M.stiffness x=(s:ℂ) • M.Y x:=by
  apply M.basis.repr.injective
  refine lp.ext <| funext fun i=>?_
  rw [M.basis.repr_apply_apply,M.basis.repr_apply_apply,←inner_conj_symm (M.basis i),
    ←inner_conj_symm (M.basis i) ((s:ℂ) • M.Y x),inner_smul_left,inner_smul_left,
    Complex.conj_ofReal,Complex.conj_ofReal,M.gap2_entry h]
  by_cases p:M.entry x i=0
  · change conj (_*M.entry x i)=conj (_*M.entry x i)
    rw [p,mul_zero,mul_zero]
  rw [r i (M.active h f i p)];rfl

include t
theorem spread (p:M.continuous_stiffness) (s:ℝ):
    ∃ i:M.Modes,0<M.mass μ x i ∧ M.gap2 μ i≠s:=by
  by_contra! v
  have e:=M.one_level h f s v
  have y:M.Y x=0:=by
    exact lp.ext <| funext fun i=>p s (M.Y x i) (congrArg (fun a:Ladder Z=>a i) e)
  have b:=M.commutator x
  rw [y,inner_zero_left,t,one_pow,Complex.zero_re] at b
  exact zero_ne_one b

theorem two_atoms (p:M.continuous_stiffness):
    ∃ u v:ℝ,u≠v ∧ 0<M.law μ x {u} ∧ 0<M.law μ x {v}:=by
  have yes (i:M.Modes) (c:0<M.mass μ x i):0<M.law μ x {M.gap2 μ i}:=by
    apply pos_iff_ne_zero.mpr
    rw [ne_eq,law,Atoms.where_iff _ _ _ (measurableSet_singleton _)]
    exact fun k=>k i c rfl
  obtain ⟨j,g,_⟩:=M.spread h t f p 0
  obtain ⟨i,b,w⟩:=M.spread h t f p (M.gap2 μ j)
  exact ⟨_,_,w,yes i b,yes j g⟩

end Mode

end UV.RadialLight
