import UV.PhotonLimitFirstLimit

/-! Shared parameters, the explicit small-charge range, and a cofinal sequence of spatial tori. No state or spectral input is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


structure Parameters where
  a:ℝ
  m:ℝ
  σ:ℝ
  g:ℝ
  ha:0<a
  hs:0<σ
  hg:2*|g|<m

namespace Parameters
variable (P:Parameters)
def boxAt (q R:ℝ) (h:1≤R):Cell:=⟨R,P.a,P.m,P.σ,P.g,q,h,P.ha,P.hs,P.hg⟩
def Budget (C:ℝ):Prop:=0≤C ∧ ∀ R:ℝ,1≤R→(∑' k,price P.m P.σ P.g R k)≤C
theorem budget:∃ C,P.Budget C:=by
  obtain ⟨C,h,w⟩:=uniform_budget P.hs P.hg
  exact ⟨C,h,fun R b=>(w R b).2⟩

def δ (C q:ℝ):=52192*C*q^2
theorem δ_nn {C:ℝ} (h:P.Budget C) (q:ℝ):0≤δ C q:=mul_nonneg
  (mul_nonneg (by norm_num) h.1) (sq_nonneg q)

def side_seq (n:ℕ):ℝ:=1+n
theorem side_seq_large:Tendsto side_seq atTop atTop:=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
theorem side_seq_ge (n:ℕ):1≤side_seq n:=le_add_of_nonneg_right (Nat.cast_nonneg _)
end Parameters


end Cell
end UV.PhotonLimit
