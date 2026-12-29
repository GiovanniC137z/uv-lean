import UV.LocalNormalIntegrate

/-! Uniform summation of spinor entries, including mass projections of both signs and all finite powers from the scalar phase expansion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {ι α:Type} [Fintype ι] {f g:α→Sample ι→ℂ}

theorem plus_tame (e:Tame f) (a:Tame g):Tame (fun r x=>f r x+g r x):=by
  obtain ⟨m,C,k,p,q⟩:=e
  obtain ⟨l,B,b,t,u⟩:=a
  refine ⟨fun r=>(m r).add (l r),C+B,k+b,by positivity,fun r R h x hx=>?_⟩
  have v:=q r R h x hx
  have w:=u r R h x hx
  have j:C*(1+R)^k+B*(1+R)^b≤(C+B)*(1+R)^(k+b):=by
    rw [add_mul];gcongr <;> linarith
  refine ⟨(norm_add_le ..).trans ((add_le_add v.1 w.1).trans j),fun y hy=>?_⟩
  rw [add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add (v.2 y hy) (w.2 y hy)).trans ?_)
  rw [←add_mul];exact mul_le_mul_of_nonneg_right j (norm_nonneg _)

theorem sum_tame {β:Type} (s:Finset β) (u:β→α→Sample ι→ℂ) (h:∀ i,Tame (u i)):
    Tame (fun a x=>∑ i∈s,u i a x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    exact tame_const _ (by norm_num:(0:ℝ)≤0) (by simp)
  | @insert i s m ih=>
    simp only [Finset.sum_insert m]
    exact plus_tame (h i) ih

theorem pow_tame (e:Tame f) (N:ℕ):Tame (fun a x=>f a x^N):=by
  induction N with
  | zero=>
    simp only [pow_zero]
    exact tame_const _ (by norm_num:(0:ℝ)≤1) (by simp)
  | succ n ih=>
    simp only [pow_succ]
    exact ih.mul e


end UV.LocalNormal
