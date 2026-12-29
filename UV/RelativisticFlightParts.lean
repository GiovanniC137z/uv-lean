import UV.RelativisticFlightSampling
import UV.RelativisticFlightTransform

/-! Exact summation by parts, including the two end terms. Every supported deterministic primitive is evaluated on its original time interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

variable {f:ℝ→ℂ}
def primitive (T:ℝ) (f:ℝ→ℂ) (s:ℝ):ℂ:=∫ t in Ioc s T,f t

theorem sample_formula (h:0<T) (fi:Integrable f (slab T)) (p:S) (n:ℕ) (w:Track):
    approxT T p f n w=∑ i∈Finset.range (4^n),
      (∫ t in tick T n i,f t)*Z p (node T n i) w:=by
  have e (t:ℝ):f t*sample T p n w t=∑ i∈Finset.range (4^n),
      (tick T n i).indicator (fun y=>f y*Z p (node T n i) w) t:=by
    rw [sample,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by by_cases a:t∈tick T n i <;> simp [a]
  unfold approxT
  simp_rw [e]
  rw [integral_finset_sum (f:=fun i=>(tick T n i).indicator (fun y=>f y*Z p (node T n i) w)) _ (fun i _=>(fi.mul_const _).indicator measurableSet_Ioc)]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [tick,integral_indicator measurableSet_Ioc,slab,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc (node_lo h n i)
      (node_hi h (show i+1≤4^n from Finset.mem_range.mp hi))),integral_mul_const]

theorem primitive_split (fi:Integrable f (slab T)) {s t:ℝ} (hs:0≤s) (b:s≤t) (ht:t≤T):
    (∫ u in Ioc s t,f u)=primitive T f s-primitive T f t:=by
  rw [eq_sub_iff_add_eq,primitive,primitive]
  have i:IntegrableOn f (Ioc 0 T):=fi
  rw [←intervalIntegral.integral_of_le b,←intervalIntegral.integral_of_le ht,
    ←intervalIntegral.integral_of_le (b.trans ht)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le b).mpr (i.mono_set (Ioc_subset_Ioc hs ht)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (i.mono_set (Ioc_subset_Ioc (hs.trans b) le_rfl)))

theorem summation (z a:ℕ→ℂ) (r:ℕ):
    (∑ i∈Finset.range r,(a i-a (i+1))*z i)=
      a 0*z 0+(∑ i∈Finset.range r,a (i+1)*(z (i+1)-z i))-a r*z r:=by
  induction r with
  | zero=>simp
  | succ r ih=>rw [Finset.sum_range_succ,Finset.sum_range_succ,ih];ring

theorem summation_step (h:0<T) (fi:Integrable f (slab T)) (p:S) (n:ℕ) (w:Track):
    approxT T p f n w=primitive T f 0*Z p 0 w+
      diffSum (node T n) (fun i=>primitive T f (node T n (i+1))) p (4^n) w:=by
  rw [sample_formula h fi]
  let a:=fun i=>primitive T f (node T n i)
  let z:=fun i=>Z p (node T n i) w
  refine Eq.trans (b:=∑ i∈Finset.range (4^n),(a i-a (i+1))*z i)
    (Finset.sum_congr rfl fun i hi=>?_) ?_
  · exact congrArg (·*z i) (primitive_split fi (node_lo h n i) (node_mono h n (Nat.le_succ i))
      (node_hi h (show i+1≤4^n from Finset.mem_range.mp hi)))
  rw [summation]
  have u:a (4^n)=0:=by simp [a,node_end,primitive]
  rw [u,zero_mul,sub_zero]
  simp only [a,z,node_zero,diffSum]


end UV.Flight
