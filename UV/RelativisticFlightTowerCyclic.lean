import UV.RelativisticFlightTowerWords

/-! An invariant closed subspace argument for completeness. The cyclic projection commutes with both families since the finite occupations are stable under both. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open UV.ThermalPair.Occupation
local notation "sg" => UV.ThermalPair.Occupation.sign
variable [LinearOrder J] {A:J→H→L[ℂ]H} (a:CAR A) (u:H) (e:∀ i,A i u=0)

def hull (A:J→H→L[ℂ]H) (u:H):Submodule ℂ H:=
  (Submodule.span ℂ (range (ket A u))).topologicalClosure

theorem inside (s:Finset J):ket A u s∈hull A u:=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self s))

theorem stable (B:H→L[ℂ]H) (h:∀ s,B (ket A u s)∈hull A u):
    ∀ v∈hull A u,B v∈hull A u:=by
  have e:Submodule.span ℂ (range (ket A u))≤(hull A u).comap B.toLinearMap:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact h s
  have k:IsClosed (hull A u:Set H):=isClosed_closure
  exact fun _ y=>Submodule.topologicalClosure_minimal _ e (k.preimage B.continuous) y

include a e in
theorem CAR.invariance (i:J):
    (∀ v∈hull A u,A i v∈hull A u) ∧ (∀ v∈hull A u,star (A i) v∈hull A u):=by
  constructor
  · apply stable
    intro s
    by_cases h:i∈s
    · rw [a.erased u e _ _ h];exact Submodule.smul_mem _ _ (inside u _)
    rw [a.unused u e i s h];exact Submodule.zero_mem _
  apply stable
  intro s
  by_cases h:i∈s
  · rw [a.blocked u i s h];exact Submodule.zero_mem _
  rw [a.create u i s h];exact Submodule.smul_mem _ _ (inside u _)

omit [LinearOrder J] in
theorem project (K:Submodule ℂ H) [K.HasOrthogonalProjection] (B:H→L[ℂ]H)
    (h:∀ v∈K,B v∈K) (f:∀ v∈K,star B v∈K) (v:H):
    K.starProjection (B v)=B (K.starProjection v):=by
  have m:K.starProjection (B v)-B (K.starProjection v)∈K:=
    K.sub_mem (K.starProjection_apply_mem _) (h _ (K.starProjection_apply_mem _))
  have n:B (v-K.starProjection v)∈Kᗮ:=by
    intro w e
    rw [←adjoint_inner_left]
    exact (K.sub_starProjection_mem_orthogonal v) _ (by rw [←star_eq_adjoint];exact f _ e)
  rw [map_sub] at n
  have r:=K.orthogonal.sub_mem n (K.sub_starProjection_mem_orthogonal (B v))
  rw [sub_sub_sub_cancel_left] at r
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (r _ m))

def cyclic (A:J→H→L[ℂ]H) (u:H):H→L[ℂ]H:=
  letI : CompleteSpace (hull A u):=(show IsClosed (hull A u:Set H) from isClosed_closure).completeSpace_coe
  (hull A u).starProjection

include a e in
theorem CAR.commutes (i:J) (b:Bool) (v:H):
    cyclic A u (swapOp b (A i) v)=swapOp b (A i) (cyclic A u v):=by
  letI : CompleteSpace (hull A u):=(show IsClosed (hull A u:Set H) from isClosed_closure).completeSpace_coe
  obtain ⟨h,f⟩:=a.invariance u e i
  cases b
  · exact project _ (A i) h f v
  exact project _ (star (A i)) f (by simpa using h) v

end Model.Tower.Sea
end UV.OpticalMoment
