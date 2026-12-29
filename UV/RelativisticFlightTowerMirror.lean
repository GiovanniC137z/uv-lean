import UV.RelativisticFlightTowerKernel

/-! Reflection of the stationary charged cycle reverses times and shifts the indices of the level labels independently. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower

open SlabOrder
def bounce:ℝ ≃ᵐ ℝ where
  toFun t:=M.T-t
  invFun t:=M.T-t
  left_inv _:=sub_sub_cancel _ _
  right_inv _:=sub_sub_cancel _ _
  measurable_toFun:=measurable_const.sub measurable_id
  measurable_invFun:=measurable_const.sub measurable_id

theorem bounce_measure:MeasurePreserving (bounce M) M.slab M.slab:=by
  have e:(fun s:ℝ=>M.T-s) ⁻¹' (Ico 0 M.T)=Ioc 0 M.T:=by
    ext t
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith
  have m:=((volume:Measure ℝ).measurePreserving_sub_left M.T).restrict_preimage
    (measurableSet_Ico (a:=0) (b:=M.T))
  rw [e,Measure.restrict_congr_set Ico_ae_eq_Ioc] at m
  exact m

variable {X:Type} [MeasurableSpace X]
def spacePerm (n:ℕ):Equiv.Perm (Idx n):=Fin.revPerm.trans (Equiv.addRight 1)
def timePerm (n:ℕ):Equiv.Perm (Idx n):=(spacePerm n).trans (Equiv.addRight 1)
def mirror (n:ℕ):(Idx n→ℝ × X) ≃ᵐ (Idx n→ℝ × X):=
  let E:=MeasurableEquiv.arrowProdEquivProdArrow ℝ X (Idx n)
  let f:=MeasurableEquiv.arrowCongr' (timePerm n).symm (bounce M)
  let s:=reindex (X:=X) (spacePerm n)
  E.trans ((f.prodCongr s).trans E.symm)

theorem mirror_law (μ:Measure X) [IsFiniteMeasure μ] (n:ℕ):
    MeasurePreserving (mirror M n) (M.fullPolygonLaw μ n) (M.fullPolygonLaw μ n):=by
  let E:=MeasurableEquiv.arrowProdEquivProdArrow ℝ X (Idx n)
  have h:=measurePreserving_arrowProdEquivProdArrow ℝ X (Idx n) (fun _=>M.slab) (fun _=>μ)
  have j:=measurePreserving_arrowCongr' (fun _:Idx n=>M.slab) (fun _=>M.slab) (timePerm n).symm
    (bounce M) (fun _=>bounce_measure M)
  exact (h.symm E).comp ((j.prod (reindex_preserving μ _)).comp h)

theorem direct_mirror (i:Bool) (s t:ℝ):
    M.directSlot i (M.T-t) (M.T-s)=conj (M.directSlot i s t):=by
  have a:M.T-t-(M.T-s)=s-t:=by ring
  cases i <;> simp [directSlot,bareSlot_explicit,a,sub_lt_sub_iff_left,apply_ite (starRingEnd ℂ),←Complex.exp_conj]

theorem same_parity {n:ℕ} (i:Idx n):decide (i.val%2=0)=decide ((i.rev+1).val%2=0):=by
  have hi:=i.isLt
  simp only [decide_eq_decide,Fin.val_add,Fin.val_rev,Fin.val_one]
  by_cases u:i.val=0
  · rw [u,Nat.zero_add,show 2*n+2-1+1=2*n+2 by omega,Nat.mod_self]
  rw [Nat.mod_eq_of_lt (show 2*n+2-(i.val+1)+1<2*n+2 by omega)]
  omega

end Tower

end Model

end UV.OpticalMoment
