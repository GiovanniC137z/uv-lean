import UV.MagneticConversionClusterExpect
import UV.MagneticConversionClusterMoment
import UV.MagneticConversionClusterPolynomial

/-! Uniform control of the complete moment table and of the connected coefficient. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I] [Fintype I]
variable {α:Type} {f:I→α→Sample ι→ℂ}

def linked (A:Cov ι) (g:I→Sample ι→ℂ):ℂ:=connected (moment A g) Finset.univ

theorem measurable_linked [MeasurableSpace α] {A:α→Cov ι}
    (a:∀ x,Corr (A x)) (h:∀ i j,Measurable (fun x=>A x i j))
    (m:∀ i,Measurable (fun w:α × Sample ι=>f i w.1 w.2)):
    Measurable (fun x=>linked (A x) (fun i=>f i x)):=by
  apply (connected_smooth (Finset.univ:Finset I)).continuous.measurable.comp
    (f:=fun x=>moment (A x) (fun i=>f i x))
  apply measurable_pi_iff.mpr
  intro s
  let g:=fun (x:α) (y:Sample ι)=>∏ i∈s,f i x y
  have b:Measurable (fun w:α × Sample ι=>g w.1 w.2):=by unfold g;fun_prop
  have j (x:α):moment (A x) (fun i=>f i x) s=avg (A x) (g x):=by
    exact (avg_law _ (b.comp (measurable_const (a:=x) |>.prodMk measurable_id))).symm
  simp_rw [j]
  exact measurable_avg (f:=g) a h b

omit [LinearOrder I] in
theorem table_control (h:∀ i,Tame (f i)):
    ∃ K:ℝ,0≤K ∧ ∀ x A,Corr A→‖moment A (fun i=>f i x)‖≤K ∧
      ∀ B,Corr B→∀ ε:ℝ,0≤ε→(∀ i j,|A i j-B i j|≤ε^2)→
        ‖moment A (fun i=>f i x)-moment B (fun i=>f i x)‖≤K*ε:=by
  classical
  choose C p e using fun s=>(tame_prod s f h).average
  let K:=∑ s,C s
  have u:0≤K:=Finset.sum_nonneg fun s _=>p s
  have b (s:Finset I):C s≤K:=Finset.single_le_sum (f:=C) (fun t _=>p t) (Finset.mem_univ _)
  have w (x:α) (A:Cov ι) (s:Finset I):moment A (fun i=>f i x) s=avg A (fun y=>∏ i∈s,f i x y):=
    (avg_law _ ((tame_prod s f h).1 x)).symm
  refine ⟨K,u,fun x A a=>⟨?_,fun B g ε q l=>?_⟩⟩
  · apply (pi_norm_le_iff_of_nonneg u).mpr
    intro s
    rw [w]
    exact (e s x A a).2.1.trans (b s)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg u q)).mpr
  intro s
  rw [Pi.sub_apply,w,w]
  exact ((e s x A a).2.2 B g ε q l).trans (mul_le_mul_of_nonneg_right (b s) q)

theorem linked_stability (h:∀ i,Tame (f i)):
    ∃ K:ℝ,0≤K ∧ ∀ x A,Corr A→‖linked A (fun i=>f i x)‖≤K ∧
      ∀ B,Corr B→∀ ε:ℝ,0≤ε→(∀ i j,|A i j-B i j|≤ε^2)→
        ‖linked A (fun i=>f i x)-linked B (fun i=>f i x)‖≤K*ε:=by
  obtain ⟨R,p,u⟩:=table_control h
  obtain ⟨D,d,v,t⟩:=linked_control (Finset.univ:Finset I) R
  refine ⟨D+D*R,by positivity,fun x A a=>⟨(v _ (u x A a).1).trans
    (le_add_of_nonneg_right (by positivity)),fun B b ε q l=>?_⟩⟩
  refine (t _ _ (u x A a).1 (u x B b).1).trans
    ((mul_le_mul_of_nonneg_left ((u x A a).2 B b ε q l) d).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left d) q


end Cluster
end UV.Conversion
