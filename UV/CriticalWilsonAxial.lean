import UV.CriticalWilsonExpGrid

/-! One reciprocal coordinate detects every displacement, with a constant depending only on the actual chart. No angular equidistribution of Fourier modes is needed. -/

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

theorem detect (z:V):∃ i:Fin 4,D.gap*‖z‖≤2 * |pull D z i|:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ
    (fun i=>|pull D z i|) Finset.univ_nonempty
  refine ⟨i,le_trans (b:=‖pull D z‖) ?_ ?_⟩
  · by_cases h:z=0
    · simp [h]
    have e:D.map (D.equiv.symm z)=z:=D.equiv.apply_symm_apply z
    have g:=norm_inner_le_norm (𝕜:=ℝ) (D.equiv.symm z) (pull D z)
    rw [pull,ContinuousLinearMap.adjoint_inner_right,e,
      real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at g
    have v:=D.equiv.symm.toContinuousLinearMap.le_opNorm z
    rw [ContinuousLinearEquiv.coe_coe] at v
    have y:=g.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))
    rw [ChordFrame.gap,inv_mul_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    unfold pull
    linarith only [y,mul_nonneg (norm_nonneg z) (norm_nonneg (D.map.adjoint z))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have g:=(Finset.sum_le_sum (s:=Finset.univ) (fun j hj=>pow_le_pow_left₀
    (abs_nonneg _) (hi j hj) 2))
  simp only [Real.norm_eq_abs]
  exact g.trans_eq (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring)

theorem mom_split (z:V) (i:Fin 4) (k:TorusMode) :
    ⟪D.mom k,z⟫=(pull D z i)*(k i:ℝ)+∑ j:{j:Fin 4 // j≠i}, (k j:ℝ)*pull D z j:=by
  rw [←FlatPhoton.phase,phaseLinear_apply,mul_comm]
  exact (Fintype.sum_eq_add_sum_subtype_ne (fun j=>(k j:ℝ)*pull D z j) i)

abbrev Rest (i:Fin 4):={j:Fin 4 // j≠i}
theorem rest_card (i:Fin 4):Fintype.card (Rest i)=3:=by
  fin_cases i <;> decide

def bulk (r:ℝ) (i:Fin 4) (w:Rest i→ℤ):=
  ∏ j,exp (-(D.gap/3*r) * |(w j:ℝ)|)

include hr in
theorem transverse (i:Fin 4) (k:TorusMode):
    exp (-r*‖D.mom k‖) ≤ bulk D r i (fun j=>k j):=by
  rw [bulk,←exp_sum,←Finset.mul_sum]
  have h (j:Rest i):|(k j:ℝ)|≤latticeFrequency k:=by
    rw [←ChargedDirichlet.mode_length]
    exact PiLp.norm_apply_le (ChargedDirichlet.modeVector k) j
  have u:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h j)
  rw [Finset.sum_const,Finset.card_univ,rest_card,nsmul_eq_mul,Nat.cast_ofNat] at u
  apply exp_le_exp.mpr
  have a:=mul_le_mul_of_nonneg_left u D.gap_pos.le
  have b:=D.lower k
  linarith only [mul_le_mul_of_nonneg_left a hr.le,mul_le_mul_of_nonneg_left b hr.le]


end UV.CriticalWilson
