import UV.OpticalEndpointFormPolynomials

/-! Completeness test for the product Gaussian. Rectangular cylinder indicators are tensors and generate the entire product sigma algebra. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

variable {u:Field I} (orth:∀ (s:Finset I) (a:I→One),⟪tensor s a,u⟫=0)
include orth
omit [DecidableEq I] in
theorem box_zero (s:Finset I) (t:I→Set ℝ) (h:∀ i,MeasurableSet (t i)):
    ∫ x in (s:Set I).pi t,u x ∂white I=0:=by
  let f:=fun i=>(t i).indicator (fun _=>(1:ℂ))
  have m (i:I):MemLp (f i) 2 openingGaussianLaw:=(memLp_const _).indicator (h i)
  let v:=fun i=>(m i).toLp (f i)
  have a:∀ᵐ x ∂white I,∀ i∈s,v i (x i)=f i (x i):=
    (eventually_all_finset s).mpr fun i _=>coordinate i (m i).coeFn_toLp
  rw [←integral_indicator (MeasurableSet.pi s.countable_toSet (fun i _=>h i)),←orth s v,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a,tensor_ae s v] with x k b
  rw [b,Finset.prod_congr rfl k,RCLike.inner_apply]
  by_cases e:x∈(s:Set I).pi t
  · have z:∏ i∈s,f i (x i)=1:=Finset.prod_eq_one fun i hi=>indicator_of_mem (e i hi) _
    simp [indicator_of_mem e,z]
  · obtain ⟨i,hi,p⟩:∃ i∈s,x i∉t i:=by
      simp only [Set.mem_pi,Finset.mem_coe,not_forall] at e
      obtain ⟨j,hj,n⟩:=e;exact ⟨j,hj,n⟩
    have z:∏ i∈s,f i (x i)=0:=Finset.prod_eq_zero hi (indicator_of_notMem p _)
    simp [indicator_of_notMem e,z]

omit [DecidableEq I] in
theorem cylinders_total :u=0:=by
  have k:Integrable (fun x=>u x) (white I):= (Lp.memLp u).integrable (by norm_num)
  have q:(∫ x,u x ∂white I)=0:=by
    simpa using box_zero orth ∅ (fun _=>univ) (fun _=>MeasurableSet.univ)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (white I)).symm
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _=>k.integrableOn) ?_
  intro s hs small
  clear small
  induction s,hs using MeasurableSpace.induction_on_inter
      (generateFrom_squareCylinders (α:=fun _:I=>ℝ)).symm
      (isPiSystem_squareCylinders (fun _=>MeasurableSpace.isPiSystem_measurableSet) (fun _=>(show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ))) with
  | empty=>simp
  | basic S a=>
    obtain ⟨F,t,h,rfl⟩:=a
    exact box_zero orth F t (fun i=>h i (mem_univ i))
  | compl S m a=>rw [setIntegral_compl m k,q,a,sub_zero]
  | iUnion f d m h=>rw [integral_iUnion m d k.integrableOn];simp_rw [h,tsum_zero]

end Oscillator
end Band

end UV.WilsonForm
