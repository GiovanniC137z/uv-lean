import UV.OpticalEndpointCircleStrict
import UV.OpticalEndpointConnected

/-! Angular multiplication on the internal circle. Both orientations and the variable of a split contact are retained before absolute values are taken. -/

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
abbrev Aug (X : Type) := (Curve × Theta) × X
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

def shared (q : M.Base (Aug X) n) : M.History := (q.1,q.2.1.1)
theorem shared_m : Measurable (M.shared (n:=n) (X:=X)) :=
  measurable_fst.prodMk measurable_snd.fst.fst

theorem shift_conj (l : ℤ) (q : M.History) (t : ℝ) :
    M.shift (-l) q t=conj (M.shift l q t) := fourier_neg

theorem shift_add (l j : ℤ) (q : M.History) (t : ℝ) :
    M.shift l q t * M.shift j q t=M.shift (l+j) q t := fourier_add.symm

theorem cross_zero (l : ℤ) (q : M.History) (t : ℝ) :
    M.shift (-l) q t * M.shift l q t=1 := by
  rw [M.shift_add,neg_add_cancel,shift,fourier_zero]

theorem shift_scalar (l : ℤ) (q : M.History) (t : ℝ) (a z : ℂ) :
    M.shift l q t*(a*z)=a*(M.shift l q t*z) := mul_left_comm ..

def twist (l : ℤ) (H : M.Vertex (Aug X) n) : M.Vertex (Aug X) n where
  value q:=M.shift l (M.shared q.1) q.2.1*H.value q
  m:=((M.shift_m l).comp ((M.shared_m.comp measurable_fst).prodMk measurable_snd.fst)).mul H.m
  shift:=H.shift
  c:=H.c
  nn:=H.nn
  spatial q t ht k:=by
    rw [norm_mul,M.shift_unit,one_mul]
    exact H.spatial q t ht k

theorem retained_twist (l : ℤ) (H : M.Vertex (Aug X) n) (A B : Bundle n) :
    M.Route (Aug X) n true A.ids B.ids M.slab
      (fun q=>M.shift l (M.shared q.1) q.2.1*M.unsplit (some H) A B q) := by
  have h : (fun q : M.Point (Aug X) ℝ n=>M.shift l (M.shared q.1) q.2.1*M.unsplit (some H) A B q)
      = M.unsplit (some (M.twist l H)) A B := by
    funext q
    exact (mul_assoc ..).symm
  rw [h]
  exact .retained _ _ _

def twistedCut (l : ℤ) (H : M.Vertex (Aug X) n) (F : M.Half (Aug X) Y n) :=
  {F with hop:=some (M.twist l H)}

theorem split_twist (l : ℤ) (H : M.Vertex (Aug X) n) (F : M.Half (Aug X) Y n)
    (e : Bool) (q : M.Point (Aug X) Y n) {t : ℝ} (ht : t∈Icc 0 M.T) :
    (M.twistedCut l H F).value e q t=M.shift l (M.shared q.1) t*
      ({F with hop:=some H} : M.Half (Aug X) Y n).value e q t := by
  simp only [twistedCut,Half.value,localValue,twist,M.clip_self ht,mul_assoc]

end Model

end UV.OpticalMoment
