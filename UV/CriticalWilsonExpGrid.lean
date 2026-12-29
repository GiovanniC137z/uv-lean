import UV.CriticalWilsonTelescoping

/-! Exponential control on a three-dimensional slice, uniform in its offset. Only auxiliary bounds use cubes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)

theorem exp_compare {y:ℝ} (h:0≤y) :
    exp (-y) ≤ 4*(1+y)⁻¹^2:=by
  have u:=Real.add_one_le_exp (y/2)
  have a:1+y≤2*exp (y/2):=by linarith
  have b:=pow_le_pow_left₀ (by positivity) a 2
  have eq:exp (y/2)^2=exp y:=by rw [sq,←exp_add];congr 1;ring
  rw [mul_pow,eq] at b
  rw [exp_neg,inv_pow]
  field_simp
  linarith

def expCost (a:ℝ) := 8*(1+a)/a

theorem exp_cost_pos {a:ℝ} (ha:0<a):0<expCost a:=by unfold expCost;positivity

include hr r1 in
theorem exp_grid {a:ℝ} (ha:0<a) (s:Finset ℤ):
    ∑ j∈s,exp (-(a*r) * |(j:ℝ)|) ≤ expCost a / r:=by
  have g:=axial_positive s (mul_pos ha hr) 0
  have h (j:ℤ):exp (-(a*r) * |(j:ℝ)|)≤4*(1+|a*r*(j:ℝ)+0|)⁻¹^2:=by
    rw [add_zero,abs_mul,abs_of_pos (mul_pos ha hr),neg_mul]
    exact exp_compare (by positivity)
  apply (Finset.sum_le_sum (s:=s) (fun j _=>h j)).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left g (by norm_num:(0:ℝ)≤4)).trans
  unfold expCost
  field_simp
  nlinarith

include hr r1 in
theorem nat_grid {a:ℝ} (ha:0<a) (s:Finset ℕ):
    ∑ j∈s,exp (-(a*r)*(j+1:ℕ)) ≤ expCost a / r:=by
  let f (n:ℕ):ℤ:=n+1
  have h:=exp_grid hr r1 ha (s.image f)
  rw [Finset.sum_image (by intro i _ j _ v;dsimp [f] at v;omega)] at h
  have u(j:ℕ):|(f j:ℝ)|=((j+1:ℕ):ℝ):=by
    simp [f,abs_of_pos (by positivity:0<(j:ℝ)+1)]
  simpa only [u] using h

include hr r1 in
theorem slice_grid {a:ℝ} (ha:0<a) {J:Type} [Fintype J] [DecidableEq J]
    (s:Finset (J→ℤ)):
    ∑ w∈s,∏ j,exp (-(a*r) * |(w j:ℝ)|) ≤ (expCost a/r)^Fintype.card J:=by
  let t:=fun j:J=>s.image (fun w=>w j)
  have sub:s⊆Fintype.piFinset t:=fun w hw=>Fintype.mem_piFinset.mpr fun j=>
    Finset.mem_image.mpr ⟨w,hw,rfl⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>
    Finset.prod_nonneg (fun _ _=>(exp_pos _).le))).trans
  rw [←Finset.prod_univ_sum t (fun _ (k:ℤ)=>exp (-(a*r) * |(k:ℝ)|))]
  exact (Finset.prod_le_prod (fun _ _=>Finset.sum_nonneg (fun _ _=>(exp_pos _).le))
    (fun j _=>exp_grid hr r1 ha (t j))).trans_eq (by simp [div_pow])


end UV.CriticalWilson
