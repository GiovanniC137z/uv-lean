import UV.RelativisticFlightTowerDomain
import UV.RelativisticFlightTowerVacuum

/-! The weighted level count controls the inverse squared dispersion on each spatial mode. The hopping itself is Hilbert–Schmidt with summable spatial cost. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

def lab:Label→State:=Sum.elim id id

theorem scheme:Summable (fun i:Label=>D.C.w (lab i)):=Summable.sum _ D.C.finite D.C.finite

def charge:Label→ℝ:=Sum.elim (fun _=>1) (fun _=>-1)
theorem magnitude (i:Label):|D.signed M x i|=(D.rates M x).speed (lab i):=by
  have h:=M.hm.trans_le ((D.rates M x).lo (lab i))
  cases i
  · exact abs_of_pos h
  rw [signed,abs_neg];exact abs_of_pos h

theorem signed_ge (i:Label):limit M x≤|D.signed M x i|:=by rw [D.magnitude];exact D.gap M x _
theorem signed_nonzero (i:Label):D.signed M x i≠0:=
  abs_pos.mp ((limit_pos M x).trans_le (D.signed_ge M x _))

theorem inverse_bill (i:Label):
    |D.signed M x i|⁻¹≤(1+M.m⁻¹)/D.C.scale (lab i).1:=by
  rw [D.magnitude,le_div_iff₀ (D.C.scale_pos _),inv_mul_eq_div,
    div_le_iff₀ (M.hm.trans_le ((D.rates M x).lo _)),add_mul,one_mul]
  have q:D.C.level (lab i).1≤(D.rates M x).speed (lab i):=
    (le_add_of_nonneg_left M.hm.le).trans (Flight.energy_ge ..)
  have u:1≤M.m⁻¹*(D.rates M x).speed (lab i):=by
    rw [inv_mul_eq_div,one_le_div M.hm];exact (D.rates M x).lo _
  unfold Collar.scale;linarith

theorem inverse_sums:Summable (fun i=>|D.signed M x i|⁻¹^2):=by
  refine (D.scheme.mul_left ((1+M.m⁻¹)^2)).of_nonneg_of_le (fun _=>sq_nonneg _) fun i=>?_
  apply (pow_le_pow_left₀ (by positivity) (D.inverse_bill M x i) 2).trans_eq
  rw [div_pow,Collar.w,mul_one_div]

theorem mix_sum:Summable (fun i=>‖D.mix x (D.onsite i)‖^2) ∧
    (∑' i,‖D.mix x (D.onsite i)‖^2)≤2*D.sizeBound*Grid.shell 4 x:=by
  let A:=D.bare x
  have p:Summable (fun i=>‖A (D.C.basis i)‖^2):=operator_square_columns ..
  have u:=square_adjoint_columns D.C.basis A p
  let f:=fun i=>‖D.mix x (D.onsite i)‖^2
  have b:f ∘ Sum.inl=fun i=>‖A.adjoint (D.C.basis i)‖^2:=by
    funext i
    have l:D.mix x (D.onsite (.inl i))=D.minus (A.adjoint (D.C.basis i)):=by
      simp [D.onsite_at,mix,atom,plus,minus,A]
    unfold f;rw [Function.comp_apply,l,D.norm_minus]
  have c:f ∘ Sum.inr=fun i=>‖A (D.C.basis i)‖^2:=by
    funext i
    have l:D.mix x (D.onsite (.inr i))=D.plus (A (D.C.basis i)):=by
      simp [D.onsite_at,mix,atom,plus,minus,A]
    unfold f;rw [Function.comp_apply,l,D.norm_plus]
  have d:HasSum f ((∑' i,‖A.adjoint (D.C.basis i)‖^2)+(∑' i,‖A (D.C.basis i)‖^2)):=
    HasSum.sum (b.symm ▸ u.hasSum) (c.symm ▸ p.hasSum)
  refine ⟨d.summable,d.tsum_eq.le.trans ?_⟩
  unfold A bare
  rw [square_adjoint,square_columns,←two_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.square_price x 0) (by norm_num)

end Hop
end Tower
end Model
end UV.OpticalMoment
