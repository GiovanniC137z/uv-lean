import UV.CriticalWilsonExpGrid

/-! Sharp r⁻² Maxwell variance price, uniform on the cell and on every finite subset of zero-mean physical modes. -/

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

open private UV.ResumeCurvatureRawBounds.mem_shell UV.ResumeCurvatureRawBounds.shell_card_le from UV.ResumeCurvatureRawBounds

def varCost := (80/D.gap^3)*expCost D.gap

theorem var_pos:0<varCost D:=by
  unfold varCost; have:=D.gap_pos; have:=exp_cost_pos this;positivity

theorem gap_mode (k:MeanZeroMode):D.gap≤‖D.mom k‖:=by
  have h:=Nat.pos_of_ne_zero (latticeHeight_ne_zero k.property)
  have l:1≤latticeFrequency k:=le_trans (by exact_mod_cast h) (latticeHeight_le_latticeFrequency k)
  exact (le_mul_of_one_le_right D.gap_pos.le l).trans (D.lower k)

theorem gap_pos (k:MeanZeroMode):0<‖D.mom k‖:=D.gap_pos.trans_le (gap_mode D k)

def heatVariance (r:ℝ) (k:MeanZeroMode) := (exp (-r*‖D.mom k‖)/‖D.mom k‖)^2

include hr in
theorem shell_bound (j:ℕ) (t:Finset MeanZeroMode)
    (u:∀ k∈t,latticeHeight k=j+1):
    ∑ k∈t,heatVariance D r k≤
      (80/(r*D.gap^3))*exp (-(D.gap*r)*(j+1:ℕ)):=by
  let N:ℝ:=(j+1:ℕ)
  let E:=exp (-(D.gap*r)*N)
  have n:0<N:=by dsimp [N];positivity
  have a:=D.gap_pos
  have p:0<E:=exp_pos _
  have f (k:MeanZeroMode) (hk:k∈t):heatVariance D r k≤(E/(D.gap*N))^2:=by
    have b:D.gap*N≤‖D.mom k‖:=by
      have h:=latticeHeight_le_latticeFrequency k
      rw [u k hk] at h
      exact (mul_le_mul_of_nonneg_left h a.le).trans (D.lower k)
    apply pow_le_pow_left₀ (div_nonneg (exp_pos _).le (norm_nonneg _))
    exact div_le_div₀ p.le (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left b hr.le]))
      (by positivity) b
  have v:(t.card:ℝ)≤80*N^3:=by
    apply le_trans _ (UV.ResumeCurvatureRawBounds.shell_card_le j)
    exact Nat.cast_le.mpr (Finset.card_le_card fun k hk=>
      (UV.ResumeCurvatureRawBounds.mem_shell j k).mpr (u k hk))
  apply (Finset.sum_le_sum f).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans
  have w:D.gap*r*N*E≤1:=by
    unfold E
    rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp (D.gap*r*N)]
  change _≤80/(r*D.gap^3)*E
  field_simp
  linarith only [w]

include hr r1 in
theorem field_sum (s:Finset MeanZeroMode) :
    ∑ k∈s,heatVariance D r k≤varCost D/r^2:=by
  classical
  let f:=fun k:MeanZeroMode=>latticeHeight k-1
  rw [←Finset.sum_fiberwise_of_maps_to (t:=s.image f) (g:=f) (fun k hk=>Finset.mem_image_of_mem f hk)]
  have h (j:ℕ) (k:MeanZeroMode) (hk:k∈s.filter (fun i=>f i=j)) : latticeHeight k=j+1:=by
    have q:=(Finset.mem_filter.mp hk).2
    have g:=latticeHeight_ne_zero k.property
    unfold f at q;omega
  apply (Finset.sum_le_sum (fun j _=>shell_bound D hr j _ (h j))).trans
  rw [←Finset.mul_sum]
  have a:=D.gap_pos
  exact (mul_le_mul_of_nonneg_left (nat_grid hr r1 a _) (by positivity:0≤80/(r*D.gap^3))).trans_eq
    (by unfold varCost;ring)


end UV.CriticalWilson
