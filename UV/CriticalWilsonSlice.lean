import UV.CriticalWilsonAxial

/-! Longitudinal covariance summation in the complete Maxwell grid. The estimate is uniform in the direction and size of the displacement. -/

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
open UV.RelativeSoft.FlatPhoton

def band (r:ℝ) (z:V) (k:MeanZeroMode):=
  exp (-r*‖D.mom k‖)*((1+|⟪D.mom k,z⟫|)⁻¹^2)

def split (i:Fin 4) (k:MeanZeroMode):= (fun j:Rest i=>k.val j,k.val i)

theorem split_inj (i:Fin 4) :Function.Injective (split i):=by
  intro k l e
  apply Subtype.ext
  funext j
  by_cases h:j=i
  · subst j; exact congrArg Prod.snd e
  exact congrFun (congrArg Prod.fst e) ⟨j,h⟩

def linearBand (r:ℝ) (z:V) (i:Fin 4) (w:Rest i→ℤ) (a:ℤ):=
  bulk D r i w*(1+|pull D z i*(a:ℝ)+(∑ j,(w j:ℝ)*pull D z j)|)⁻¹^2

include hr in
theorem linear_bound (z:V) (i:Fin 4) (k:MeanZeroMode) :
    band D r z k ≤ linearBand D r z i (split i k).1 (split i k).2:=by
  rw [band,mom_split D z i]
  exact mul_le_mul_of_nonneg_right (transverse D hr i k) (sq_nonneg _)

theorem sum_line (z:V) (i:Fin 4) (b:pull D z i≠0) (w:Rest i→ℤ) (T:Finset ℤ):
    ∑ a∈T,linearBand D r z i w a ≤ bulk D r i w*((1+|pull D z i|)/|pull D z i| * 2):=by
  unfold linearBand
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (axial _ b _) (Finset.prod_nonneg fun _ _=>(exp_pos _).le)

include hr r1 in
theorem sum_band (z:V) (i:Fin 4) (b:pull D z i≠0) (s:Finset MeanZeroMode):
    ∑ k∈s,band D r z k≤
      (expCost (D.gap/3)/r)^3*((1+|pull D z i|)/|pull D z i| * 2):=by
  let W:=(s.image (split i)).image Prod.fst
  let T:=(s.image (split i)).image Prod.snd
  let f (y:(Rest i→ℤ) × ℤ):=linearBand D r z i y.1 y.2
  have sub:s.image (split i) ⊆ W ×ˢ T:=fun y hy=>Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hy,Finset.mem_image_of_mem _ hy⟩
  have h:∑ k∈s,band D r z k≤∑ y∈s.image (split i),f y:=by
    rw [Finset.sum_image (split_inj i).injOn]
    exact Finset.sum_le_sum fun k _=>linear_bound D hr z i k
  apply h.trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _=>
    mul_nonneg (Finset.prod_nonneg (fun _ _=>(exp_pos _).le)) (sq_nonneg _)).trans
  rw [Finset.sum_product]
  apply (Finset.sum_le_sum (fun w _=>sum_line D z i b w T)).trans
  rw [←Finset.sum_mul,←rest_card i]
  have:=D.gap_pos
  exact mul_le_mul_of_nonneg_right (slice_grid hr r1 (by positivity:0<D.gap/3) W) (by positivity)


end UV.CriticalWilson
