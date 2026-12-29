import UV.OpticalEndpointBundleNeutral
import UV.OpticalEndpointBundleStrict

/-! Strict positivity survives Haar averaging and arbitrary nonzero positive trace-class preparation. The preparation, reference connection, and angular charge remain fixed throughout. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)

open Rotor

def neutralDiagonal (v:State):= ∫ q,M.neutralForm S v v q ∂M.neutralLaw

theorem neutral_diag (v:State) :
    0≤(M.neutralDiagonal S v).re ∧ (M.neutralDiagonal S v).im=0 ∧
      (v≠0→0<(M.neutralDiagonal S v).re) := by
  let g (x:Cell):= (M.decay:ℂ)*M.flatPair S x v v
  obtain ⟨_,_,b⟩:=M.neutral_bound S
  have a:Integrable (M.neutralForm S v v) (M.geometry.prod cube):=(b v v).1
  have i:Integrable g cube:=by
    have c:=a.integral_prod_right
    simp only [neutralForm,integral_const_mul] at c
    exact c
  have e:M.neutralDiagonal S v=∫ x,g x ∂cube:=by
    rw [neutralDiagonal,neutralLaw,integral_prod_symm _ a]
    simp only [g,flatPair,neutralForm,integral_const_mul]
  have r:(∫ x,(g x).re ∂cube)=(∫ x,g x ∂cube).re:=integral_re i
  have m:(∫ x,(g x).im ∂cube)=(∫ x,g x ∂cube).im:=integral_im i
  rw [e,←r,←m]
  have n (x:Cell):0≤(g x).re:=by
    unfold g
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg M.decay_pos.le (M.flat_nonneg S x v)
  refine ⟨integral_nonneg n,?_,fun h=>?_⟩
  · have z (x:Cell):(g x).im=0:=by
      unfold g
      rw [Complex.im_ofReal_mul,(M.flat_comparison S x v).2,mul_zero]
    simp_rw [z,integral_zero]
  apply (integral_pos_iff_support_of_nonneg n i.re).mpr
  have y (x:Cell):0<(g x).re:=by
    unfold g
    rw [Complex.re_ofReal_mul]
    exact mul_pos M.decay_pos (M.magnetic_diagonal S x h).1
  rw [show Function.support (fun x=>(g x).re)=univ from eq_univ_of_forall fun x=>(y x).ne',
    measure_univ]
  exact zero_lt_one

variable (d:Preparation)

theorem prepared_series :
    HasSum (fun j=>M.neutralDiagonal S (d.v j)) (M.neutralVacuum S d).value := by
  have i:Integrable (d.folded (M.neutralForm S)) (Measure.count.prod M.neutralLaw):=
    M.neutral_good S d
  have h:Integrable (fun j=>M.neutralDiagonal S (d.v j)) Measure.count:=i.integral_prod_left
  have s:= (integrable_count_iff.mp h).of_norm.hasSum
  have e:(M.neutralVacuum S d).value=∑' k,M.neutralDiagonal S (d.v k) := by
    change (∫ q,d.folded (M.neutralForm S) q ∂Measure.count.prod M.neutralLaw)=_
    rw [integral_prod _ i,integral_countable' i.integral_prod_left]
    simp only [count_real_singleton,one_smul,neutralDiagonal,Preparation.folded]
  rwa [e]

theorem sector_strict : 0<(M.neutralVacuum S d).value.re ∧ (M.neutralVacuum S d).value.im=0 := by
  obtain ⟨i,h⟩:=d.nz
  have s:=M.prepared_series S d
  have r:=Complex.hasSum_re s
  have z:=Complex.hasSum_im s
  refine ⟨?_,z.unique ?_⟩
  · rw [←r.tsum_eq]
    exact r.summable.tsum_pos (fun k=>(M.neutral_diag S (d.v k)).1) i
      ((M.neutral_diag S (d.v i)).2.2 h)
  · have e:(fun k=>(M.neutralDiagonal S (d.v k)).im)=(fun _=>0) :=
      funext fun k=>(M.neutral_diag S (d.v k)).2.1
    rw [e]
    exact hasSum_zero

theorem own_nonzero : (M.neutralVacuum S d).value≠0 := by
  intro h
  have p:=(M.sector_strict S d).1
  rw [h,Complex.zero_re] at p
  exact lt_irrefl _ p

end Model

end UV.OpticalMoment
