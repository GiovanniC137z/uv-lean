import UV.CriticalWilsonSobolev

/-! A physical momentum ball in a spin-degenerate box gives a finite-rank comparison on an arbitrary full reciprocal lattice. No cut is made in the source. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
open UV.ChargeGrowth
variable {D:ChordFrame} {m:ℝ} (hm:0<m)
open UV.FurtherCurvatureShell
variable (p:Point D) (e:ℝ) (u:V)

def rankPrice (D:ChordFrame):=4*(2/D.gap+1)^4

theorem rank_one (D:ChordFrame):0<rankPrice D:=by
  unfold rankPrice;have:=D.gap_pos;positivity

theorem rank (D:ChordFrame) {R:ℝ} (hr:1≤R) :
    ∃ s:Finset Ix, (s.card:ℝ)≤rankPrice D * R^4 ∧ ∀ j∉s,R≤‖momentum D j‖:=by
  let N:=⌊R/D.gap⌋₊
  let S:Finset WholeIndex:=Finset.univ ×ˢ modeBox N
  have A:=D.gap_pos
  have a:=zero_lt_one.trans_le hr
  refine ⟨S.image blockOrder.symm,?_,?_⟩
  · rw [Finset.card_image_of_injective _ blockOrder.symm.injective]
    simp only [S,Finset.card_product,Finset.card_univ,Fintype.card_fin,modeBox_card,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,rankPrice]
    rw [mul_assoc,←mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have u:(N:ℝ)≤R/D.gap:=Nat.floor_le (by positivity)
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith
  intro j hj
  have h:N < latticeHeight (blockOrder j).2:=by
    by_contra! h
    exact hj (Finset.mem_image.mpr ⟨blockOrder j,Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(latticeHeight_le _ _).mp h⟩,blockOrder.symm_apply_apply _⟩)
  have v:R/D.gap≤(latticeHeight (blockOrder j).2:ℝ):=
    (Nat.lt_floor_add_one (R/D.gap)).le.trans (by exact_mod_cast h)
  rw [div_le_iff₀ A,mul_comm] at v
  exact v.trans ((mul_le_mul_of_nonneg_left (latticeHeight_le_latticeFrequency _) A.le).trans
    (D.lower _))

theorem tail {L R:ℝ} (h:ShiftCost p e m L) (hr:0<R) (s:Finset Ix)
    (u:∀ j∉s,R≤‖momentum D j‖) :
    ‖(hop D p.hs p.F m 0 e).2‖^2 ≤ low (hop D p.hs p.F m 0 e).2 s + 4*L^2/R^2:=by
  let A:=(hop D p.hs p.F m 0 e).2
  apply le_of_tendsto (mass_total A)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [←Finset.sum_sdiff ht,add_comm]
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  apply le_trans _ (finite_sobolev p e h (t \ s))
  refine Finset.sum_le_sum fun j hj=>?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le
    (u j (Finset.mem_sdiff.mp hj).2) 2) (mass_nn A _)


end UV.CriticalWilson
