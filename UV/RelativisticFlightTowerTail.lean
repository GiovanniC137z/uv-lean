import UV.RelativisticFlightTowerSieve

/-! A simultaneous vacuum for cofinally many band operators. The subspace of finite tail excitations stays uniformly away from the reference vector by the summability estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [DecidableEq J] {A:J→H→L[ℂ]H} (a:CAR A)

def tails (A:J→H→L[ℂ]H) (s:Finset J):Submodule ℂ H where
  carrier:={v |∃ t:Finset J,Disjoint t s ∧ ∀ z:H,(∀ i∈t,A i z=0)→⟪z,v⟫=0}
  zero_mem':=⟨∅,by simp,by simp⟩
  add_mem':=by
    rintro v w ⟨t,a,h⟩ ⟨u,b,k⟩
    refine ⟨t∪u,Finset.disjoint_union_left.mpr ⟨a,b⟩,fun z f=>?_⟩
    rw [inner_add_right,h z (fun i hi=>f i (Finset.mem_union_left _ hi)),
      k z (fun i hi=>f i (Finset.mem_union_right _ hi)),add_zero]
  smul_mem':=by
    rintro r v ⟨t,a,h⟩
    exact ⟨t,a,fun z f=>by rw [inner_smul_right,h z f,mul_zero]⟩

theorem absent (s:Finset J) (v:H) (h:v ∈ (tails A s)ᗮ) (i:J) (e:i∉s):A i v=0:=by
  have b:star (A i) (A i v)∈tails A s:=by
    refine ⟨{i},by simpa using e,fun z f=>?_⟩
    rw [star_eq_adjoint,adjoint_inner_right,f i (by simp),inner_zero_left]
  have g:=h _ b
  rw [star_eq_adjoint,adjoint_inner_left] at g
  exact inner_self_eq_zero.mp g

include a in
theorem CAR.beyond (v:H) (n:‖v‖=1) (f:Summable (fun i=>‖A i v‖^2)):
    ∃ (s:Finset J) (w:H),w≠0 ∧ ∀ i,i∉s→A i w=0:=by
  obtain ⟨s,c⟩:=summable_iff_vanishing_norm.mp f (1/2) (by norm_num)
  have p:(tails A s)ᗮ≠⊥:=by
    intro b
    have h:v∈closure (tails A s:Set H):=by
      change v∈(tails A s).topologicalClosure
      rw [Submodule.topologicalClosure_eq_top_iff.mpr b]
      trivial
    obtain ⟨u,⟨t,h,e⟩,l⟩:=Metric.mem_closure_iff.mp h (1/2) (by norm_num)
    obtain ⟨w,k,g,y⟩:=a.sieve t v
    have r:=c t h
    rw [Real.norm_eq_abs] at r
    have m:‖w‖^2≤‖w‖*‖v-u‖:=by
      rw [norm_sq_eq_re_inner (𝕜:=ℂ),g w k,←sub_zero ⟪w,v⟫,←e w k,←inner_sub_right]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
    rw [dist_eq_norm] at l
    rw [n] at y
    nlinarith [(le_abs_self _).trans_lt r,norm_nonneg w,norm_nonneg (v-u)]
  obtain ⟨w,h,n⟩:=(Submodule.ne_bot_iff _).mp p
  exact ⟨s,w,n,absent s _ h⟩

end Model.Tower.Sea
end UV.OpticalMoment
