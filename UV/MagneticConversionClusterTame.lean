import UV.MagneticConversionClusterDraw

/-! Uniform polynomial bounds in the normal samples on a ball of arbitrary radius. The parameter can include all positions, momenta, slab times and graph marks. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {α:Type} {f g:α→Sample ι→ℂ}

def Tame (f:α→Sample ι→ℂ):Prop:=
  (∀ a,Measurable (f a)) ∧ ∃ (C:ℝ) (k:ℕ),0≤C ∧ ∀ a r,0≤r→∀ x,‖x‖≤r→
    ‖f a x‖≤C*(1+r)^k ∧ ∀ y,‖y‖≤r→‖f a x-f a y‖≤C*(1+r)^k*‖x-y‖

omit [DecidableEq ι] in
theorem tame_const (u:α→ℂ) {C:ℝ} (h:0≤C) (e:∀ a,‖u a‖≤C):
    Tame (ι:=ι) (fun a _=>u a):=by
  refine ⟨fun _=>measurable_const,C,0,h,fun a _ _ _ _=>⟨by simpa using e a,fun y _=>?_⟩⟩
  rw [sub_self,norm_zero]
  simp only [pow_zero];positivity

omit [DecidableEq ι] in
theorem Tame.pre {β:Type} (h:Tame f) (u:β→α):Tame (fun b=>f (u b)):=by
  obtain ⟨m,C,k,p,e⟩:=h
  exact ⟨fun b=>m (u b),C,k,p,fun b=>e (u b)⟩

omit [DecidableEq ι] in
theorem Tame.mul (h:Tame f) (hg:Tame g):Tame (fun a x=>f a x*g a x):=by
  obtain ⟨m,C,k,p,e⟩:=h
  obtain ⟨n,D,l,q,d⟩:=hg
  refine ⟨fun a=>(m a).mul (n a),2*C*D,k+l,by positivity,fun a r z x hx=>?_⟩
  obtain ⟨b,v⟩:=e a r z x hx
  obtain ⟨u,w⟩:=d a r z x hx
  rw [pow_add]
  constructor
  · rw [norm_mul]
    refine (mul_le_mul b u (norm_nonneg _) (by positivity)).trans ?_
    nlinarith only [show 0≤C*D*((1+r)^k*(1+r)^l) by positivity]
  intro y hy
  rw [show f a x*g a x-f a y*g a y=
    (f a x-f a y)*g a x+f a y*(g a x-g a y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (v y hy) u (norm_nonneg _) (by positivity))
    (mul_le_mul (e a r z y hy).1 (w y hy) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

omit [DecidableEq ι] in
theorem tame_prod {J:Type} (s:Finset J) (f:J→α→Sample ι→ℂ) (h:∀ i,Tame (f i)):
    Tame (fun a x=>∏ i∈s,f i a x):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact tame_const _ (by norm_num:(0:ℝ)≤1) (by simp)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih


end Cluster
end UV.Conversion
