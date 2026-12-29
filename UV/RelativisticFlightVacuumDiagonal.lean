import UV.RelativisticFlightVacuumFourier

/-! The dispersive form and the entire instantaneous Gauss square preserve the angular grade. A nonzero overlap of two removal fields must have the same residual state and the same species on both sides. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (l:ℤ) (r:ℝ) (a b:fibres n) (c f:ℂ)

theorem jump_selection (s:Residual n) (u:SpinFrame n)
    (p:slot M u s e all r (Finsupp.single a c) (Finsupp.single b f)≠0):
    winding l 0 a.1=winding l 0 b.1:=by
  by_cases i:∃ i,removal s a i
  · by_cases k:∃ i,removal s b i
    · exact winding_removal i.choose_spec k.choose_spec l 0
    apply False.elim (p ?_)
    simp only [slot,element,overlap,op_off M u s e r _ k,inner_zero_right,mul_zero,integral_zero]
  apply False.elim (p ?_)
  simp only [slot,element,overlap,op_off M u s e r _ i,inner_zero_left,mul_zero,integral_zero]

theorem electric_selection {n:ℕ} (a b:fibres n) (c f:ℂ)
    (p:Lowest.electro M e n r (Finsupp.single a c) (Finsupp.single b f)≠0):
    winding l 0 a.1=winding l 0 b.1:=by
  let P:=fun A:Finset (Signed n)=>winding l 0 A=winding l 0 b.1
  have t:=winding_sector (n:=n) l 0 (winding l 0 b.1)
  have w:Lowest.electro M e n r (Lowest.cut (Lowest.sector P) (Finsupp.single a c))
      (Finsupp.single b f)=Lowest.electro M e n r (Finsupp.single a c)
      (Lowest.cut (Lowest.sector P) (Finsupp.single b f)):=by
    unfold Lowest.electro Width.square Width.term
    exact tsum_congr fun k=>congrArg (_*·) (Lowest.shift_inner P t k _ _)
  by_contra g
  rw [singleton,singleton,if_neg (show ¬P a.1 from g),if_pos (show P b.1 from rfl)] at w
  apply p
  rw [←w]
  simp only [Lowest.electro,Width.square,Width.term,map_zero,inner_zero_left,mul_zero,tsum_zero]

end UV.WilsonForm.FlightVacuum
