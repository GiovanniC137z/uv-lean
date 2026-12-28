import UV.OpticalEndpointHopArms

/-! The two half clocks add at the midpoint on every history. The marginal law on a folded half is exactly the original construction at half the duration. -/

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
variable (M : Model false)
open Hopping
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

theorem split_cost (p:M.Path) :
    penalty j (M.cut false p)+penalty j (M.cut true p)=penalty j p := by
  change (j.val:ℝ)^2*M.timer p false+(j.val:ℝ)^2*M.timer p true=(j.val:ℝ)^2*M.clock p M.T
  rw [←mul_add,M.timer_sum]

theorem folded_density (p:M.Path) :
    f.density p=f.endWeight (M.cut false p)*f.endWeight (M.cut true p) := by
  have u : (0:ℝ)∈Icc (0:ℝ) M.half.T:=left_mem_Icc.mpr M.half.ht.le
  simp only [Hopping.Profile.density,Hopping.Profile.endWeight,Hopping.Profile.incoming,
    M.cut_val false p u,M.cut_val true p u,Bool.false_eq_true,if_false,if_true,sub_zero]
  rw [←M.split_cost (j:=j) p,neg_add,exp_add,
    show M.T*(a.e-energy)=M.half.T*(a.e-energy)+M.half.T*(a.e-energy) by
      change _=M.T/2* _+M.T/2*_;ring,exp_add]
  ring

theorem charge_cut (b:Bool) :
    (f.charged M.ht).map (M.cut b)=f.charged M.half.ht := by
  have d : M.law.map (pair M.ht)=double M.half.ht := bisection M.ht
  ext s hs
  let F:=s.indicator (fun _=>(1:ℝ≥0∞))
  have m : Measurable F := measurable_const.indicator hs
  have q:=f.two_arms M.half.ht b m
  have h : Measurable (fun z:Duo M.half.T=>f.oneWeight z.1*f.oneWeight z.2*F
      (Hopping.Profile.select b z)) :=
    (((f.one_m M.half.ht).comp measurable_fst).mul
      ((f.one_m M.half.ht).comp measurable_snd)).mul (m.comp (Hopping.Profile.select_m b))
  rw [←d,lintegral_map h (pair_m M.ht)] at q
  rw [Measure.map_apply (M.cut_m b) hs,Hopping.Profile.charged,withDensity_apply _
    (hs.preimage (M.cut_m b)),←lintegral_indicator (hs.preimage (M.cut_m b))]
  refine Eq.trans ?_ (q.trans (lintegral_indicator_one hs))
  apply lintegral_congr
  intro p
  have e : Hopping.Profile.select b (pair M.ht p)=M.cut b p := by cases b <;> rfl
  rw [e]
  change _=f.oneWeight (M.cut false p)*f.oneWeight (M.cut true p)*F (M.cut b p)
  by_cases k:M.cut b p∈s <;>
    simp [F,k,Hopping.Profile.oneWeight,M.folded_density f p,
      ENNReal.ofReal_mul (f.endWeight_nn M.half.ht _)]

end Model

end UV.OpticalMoment
