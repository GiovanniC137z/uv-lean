import UV.OpticalEndpointBundleSpatial
import UV.OpticalEndpointBundleDilation

/-! Every electric list may repeat labels. Both signs are permitted on a single hop, including the two ends of the same photon. -/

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


open UV.SlabPhoton.Vacuum
open Gap Magnetic
variable (V:ℝ) (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)
variable {n:ℕ} (σ:Fin n→Polarization) (z:Modes Photon n)

def signedInsert (e:Bool) (i:Fin n) : SpinLift :=
  fun t x y k=>Complex.I*
    (if e then conj (M.electric V p (t,x.1,y.1) k (z i) (σ i))
    else M.electric V p (t,x.1,y.1) k (z i) (σ i))

theorem one_insert (v:0<V) (e:Bool) (i:Fin n) :
    M.Inserts p 1 (M.electricC*M.ray V p hp h (z i)) (M.signedInsert V p σ z e i) := by
  refine ⟨mul_nonneg M.electric_nonneg (M.ray_nn ..),fun k=>?_,fun t x y k=>?_⟩
  · have d:Measurable (fun a:ℝ × Mesh × Mesh=>
        M.electric V p (a.1,a.2.1.1,a.2.2.1) k (z i) (σ i)):=
      M.electric_m V measurable_const (measurable_fst.prodMk
        (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)) measurable_const measurable_const _
    cases e
    · exact measurable_const.mul d
    · exact measurable_const.mul (Complex.continuous_conj.measurable.comp d)
  cases e <;> simpa only [signedInsert,norm_mul,Complex.norm_I,one_mul,
    Bool.false_eq_true,if_false,if_true,Complex.norm_conj,pow_one] using
      M.electric_bound V p hp h v t x.1 y.1 k (z i) (σ i)

def string (e:Bool) : List (Fin n)→SpinLift
  | []=>emptyLift
  | i::l=>multiplyLift (M.signedInsert V p σ z e i) (string e l)

def subtotal (l:List (Fin n)) := (l.map fun i=>M.ray V p hp h (z i)).prod

theorem subtotal_nn (l:List (Fin n)) : 0≤M.subtotal V p hp h z l :=
  by
    induction l with
    | nil=>simp [subtotal]
    | cons i l ih=>exact mul_nonneg (M.ray_nn V p hp h (z i)) ih

theorem string_insert (v:0<V) (e:Bool) (l:List (Fin n)) :
    M.Inserts p l.length (M.electricC^l.length*M.subtotal V p hp h z l)
      (M.string V p σ z e l) := by
  induction l with
  | nil=>simpa only [string,List.length_nil,pow_zero,subtotal,List.map_nil,List.prod_nil,
      one_mul] using M.empty_marks p
  | cons i l ih=>
    rw [string,List.length_cons,pow_succ,subtotal,List.map_cons,List.prod_cons]
    convert (M.one_insert V p hp h σ z v e i).combine ih using 1
    · omega
    · unfold subtotal;ring

end Model

end UV.OpticalMoment
