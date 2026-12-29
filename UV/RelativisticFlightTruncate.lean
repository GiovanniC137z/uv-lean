import UV.RelativisticFlightNoise

/-! A finite jump truncation computes its initial positions using only the retained events. The sign symmetry still holds pathwise, even at random entry times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

open Finset
variable {p e:S} {W:Visit→ℂ} {m T:ℝ}

def prefixPath (n:ℕ) (D:Set ℝ) (w:Track):=batch (inside D) (range n) w
def prefixMark (p e:S) (W:Visit→ℂ) (n:ℕ) (j:Slot) (w:Track):=
  if j.1<n then W (time j w,height j w)*cis ⟪prefixPath n (Iio (time j w)) w,p⟫ *
    ray p e (jump j w) else 0

theorem prefix_parallel (n:ℕ) (D:Set ℝ) (p:S) (i:Slot) (w:Track):
    ⟪prefixPath n D (change p i w),p⟫=⟪prefixPath n D w,p⟫:=by
  simp only [prefixPath,batch,segment,count_change,sum_inner]
  refine sum_congr rfl fun s _=>sum_congr rfl fun j _=>?_
  simp only [inside,time_change,Set.indicator]
  split
  · exact parallel _ _ _ _
  rfl

theorem prefix_odd (h:⟪p,e⟫=0) (W:Visit→ℂ) (n:ℕ):OddAt (change p) (prefixMark p e W n):=by
  intro i j w
  unfold prefixMark
  rw [time_change,height_change,prefix_parallel,jump_change]
  split_ifs <;> simp [ray_flip h]

theorem prefix_m (a:Measurable W) (p e:S) (n:ℕ) (i:Slot):
    Measurable (prefixMark p e W n i):=by
  have k:Measurable (fun w=>prefixPath n (Iio (time i w)) w):=by
    unfold prefixPath batch
    apply Finset.measurable_fun_sum
    intro s _
    refine segment_joint (v:=fun w=>inside (Iio (time i w))) measurable_id (fun j=>?_) s
    simp only [inside,Set.indicator,Set.mem_Iio]
    exact Measurable.ite (measurableSet_lt (time_m j) (time_m i)) (jump_m j) measurable_const
  unfold prefixMark;split
  · exact ((a.comp ((time_m i).prodMk (height_m i))).mul
      (cis_ct.measurable.comp (dot_m k measurable_const))).mul
      (ray_m measurable_const measurable_const (jump_m i))
  exact measurable_const

theorem prefix_sum (p e:S) (W:Visit→ℂ) (n:ℕ) (w:Track):
    Summable fun s=>segment (prefixMark p e W n) s w:=by
  apply summable_of_ne_finset_zero (s:=range n)
  intro s h
  simp [segment,prefixMark,show ¬s<n by simpa using h]

theorem prefix_limit (hm:0<m) (T:ℝ) (p e:S) (W:Visit→ℂ):
    ∀ᵐ w ∂law m T,∀ j,Tendsto (fun n=>prefixMark p e W n j w) atTop (𝓝 (horizontal p e W j w)):=by
  filter_upwards [left_ae hm T] with w h
  intro j
  have l:Tendsto (fun n=>prefixPath n (Iio (time j w)) w) atTop (𝓝 (before w (time j w))):=
    (h j).hasSum.tendsto_sum_nat
  have v:=((cis_ct.tendsto _).comp (l.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=p))))
  refine ((v.const_mul (W (time j w,height j w))).mul_const (ray p e (jump j w))).congr' ?_
  filter_upwards [eventually_gt_atTop j.1] with n a
  rw [prefixMark,if_pos a]
  rfl


end UV.Flight
