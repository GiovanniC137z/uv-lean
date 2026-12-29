import UV.RelativisticFlightMotion

/-! The longitudinal phase is pathwise invariant under an individual transverse reflection. Convergence includes times selected from the same stream, such as the left endpoint of a jump. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

theorem gated {U:Slot→Track→Prop} (hm:0<m) (T:ℝ)
    (me:∀ i,MeasurableSet {w|U i w}) (inv:∀ i j w,U j (change 0 i w)↔U j w):
    ∀ᵐ w ∂law m T,Summable fun s=>segment (fun i x=>if U i x then jump i x else 0) s w:=by
  refine terminal (p:=0) (c:=1) hm T
    (fun i=>Measurable.ite (me i) (jump_m i) measurable_const) ?_ ?_
  · intro i j w
    change (if U j (change 0 i w) then jump j (change 0 i w) else 0)=_
    simp only [inv,jump_odd i j w]
    split_ifs <;> simp
  intro j w
  rw [one_mul]
  split
  · exact le_rfl
  simp

theorem travel_ae (hm:0<m) (T:ℝ) {D:Set ℝ} (h:MeasurableSet D):
    ∀ᵐ w ∂law m T,Summable fun s=>segment (inside D) s w:=
  gated (U:=fun i w=>time i w∈D) hm T (fun i=>h.preimage (time_m i))
    (fun i j w=>by simp only [time_change])

theorem left_ae (hm:0<m) (T:ℝ):
    ∀ᵐ w ∂law m T,∀ i,Summable fun s=>segment (inside (Iio (time i w))) s w:=by
  rw [ae_all_iff]
  intro i
  exact gated (U:=fun j w=>time j w<time i w) hm T
    (fun j=>measurableSet_lt (time_m j) (time_m i))
    (fun _ _ _=>by simp only [time_change])

theorem travel_parallel (D:Set ℝ) (p:S) (i:Slot) (w:Track):
    ⟪travel D (change p i w),p⟫=⟪travel D w,p⟫:=by
  let a:=fun s=>segment (inside D) s (change p i w)
  let b:=fun s=>segment (inside D) s w
  have e:a=ᶠ[atTop] b:=by
    filter_upwards [eventually_gt_atTop i.1] with s hs
    simp only [a,b,segment,count_change]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [inside,time_change,jump_change,if_neg (show (s,j)≠i from
      fun h=>hs.ne' (congrArg Prod.fst h))]
  have q (s:ℕ):⟪a s,p⟫=⟪b s,p⟫:=by
    simp only [a,b,segment,count_change,sum_inner]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [inside,time_change,Set.indicator]
    split
    · exact parallel _ _ _ _
    rfl
  change ⟪∑' s,a s,p⟫=⟪∑' s,b s,p⟫
  by_cases h:Summable a
  · rw [real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    change innerSL ℝ p (∑' s,a s)=innerSL ℝ p (∑' s,b s)
    rw [(innerSL ℝ p).map_tsum h,(innerSL ℝ p).map_tsum (h.congr_atTop e)]
    exact tsum_congr fun s=>by
      change ⟪p,a s⟫=⟪p,b s⟫
      rw [real_inner_comm,q,real_inner_comm]
  rw [tsum_eq_zero_of_not_summable h,tsum_eq_zero_of_not_summable
    (mt (summable_congr_atTop e).mpr h)]


end UV.Flight
