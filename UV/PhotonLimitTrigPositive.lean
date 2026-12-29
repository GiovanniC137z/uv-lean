import UV.PhotonLimitTrigFinite

/-! Positivity extends from finite Weyl matrices to every continuous function of the compact character. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule

open UV.OpticalMoment Magnetic
namespace State
variable (X Y:State D F)


variable {X Y}
theorem PositivePair.finite (h:X.PositivePair Y) {a:C(Space F,ℂ)} (u:a∈span ℂ (range coordinate)):
    positive (X.reflectedValue Y a):=by
  obtain ⟨I,i,f,z,e⟩:=polynomial u
  let A (i j:I) (ω:D.Ω):=z i*conj (z j)*
    (X.atSample (coordinate (f i)) ω*conj (Y.atSample (coordinate (f j)) ω))
  have r (i j:I):Integrable (A i j) D.μ:=
    (X.product_int Y _ _).const_mul _
  have p:(fun ω=>X.atSample a ω*conj (Y.atSample a ω))=fun ω=>∑ i,∑ j,A i j ω:=by
    funext ω
    simp only [atSample,e,map_sum,map_mul,A,Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>?_
    ring
  rw [reflectedValue,p,integral_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>r i j]
  simp_rw [fun i=>integral_finset_sum Finset.univ (fun j _=>r i j)]
  simp only [A,integral_const_mul]
  exact h I f z

theorem PositivePair.cont (h:X.PositivePair Y) (a:C(Space F,ℂ)):positive (X.reflectedValue Y a):=by
  obtain ⟨v,b,t⟩:=near a
  refine positive_closure (l:=atTop) (fun n=>h.finite (b n)) ?_
  unfold reflectedValue
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>(‖a‖+1)^2)
  · exact Eventually.of_forall fun n=>(X.product_int Y (v n) (v n)).aestronglyMeasurable
  · filter_upwards [t.norm.eventually (gt_mem_nhds (lt_add_one _))] with n p
    filter_upwards with ω
    rw [norm_mul,RCLike.norm_conj,sq]
    exact mul_le_mul (((v n).norm_coe_le_norm _).trans p.le) (((v n).norm_coe_le_norm _).trans p.le)
      (norm_nonneg _) (by positivity)
  · exact integrable_const _
  filter_upwards with ω
  have s (P:State D F):Tendsto (fun n=>P.atSample (v n) ω) atTop (𝓝 (P.atSample a ω)):=
    ((continuous_eval_const (encode (P.z ω))).tendsto a).comp t
  exact (s X).mul (Complex.continuous_conj.continuousAt.tendsto.comp (s Y))

end State

end Testing
end UV.PhotonLimit
