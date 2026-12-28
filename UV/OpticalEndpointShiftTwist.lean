import UV.OpticalEndpointShiftOrbits

/-! Which sectors are permitted? A nonintegral offset works on all labels. An untwisted example keeps the odd coset and rejects the even one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace BundleGap

theorem gap_twisted (x:ℝ) (l:ℤ) (h:∀ n:ℤ,x≠n) :
    ∃ D:BundleGap,D.offset=x ∧ D.jump=l ∧ ∀ k:ℤ,D.admissible k := by
  let a:ℤ:=⌊x⌋
  have lo:(a:ℝ)<x:=(Int.floor_le x).lt_of_ne (Ne.symm (h a))
  have hi:x<(a:ℝ)+1:=Int.lt_floor_add_one x
  refine ⟨⟨x,l,min (x-a) ((a:ℝ)+1-x),lt_min (by linarith) (by linarith)⟩,rfl,rfl,?_⟩
  intro k d
  change min (x-(a:ℝ)) ((a:ℝ)+1-x) ≤ |x+(k:ℝ)+(l:ℝ)*(d:ℝ)|
  rw [add_assoc,←Int.cast_mul,←Int.cast_add]
  let t:=k+l*d
  change _≤|x+(t:ℝ)|
  rcases le_or_gt (-a) t with e|e
  · have u:-(a:ℝ)≤(t:ℝ):=by exact_mod_cast e
    exact (min_le_left ..).trans ((show x-(a:ℝ)≤x+t by linarith).trans (le_abs_self _))
  · have u:(t:ℝ)+1≤-(a:ℝ):=by exact_mod_cast (show t+1≤ -a by omega)
    exact (min_le_right ..).trans ((show (a:ℝ)+1-x≤ -(x+t) by linarith).trans (neg_le_abs _))

def oddBundle:BundleGap:=⟨0,2,1,zero_lt_one⟩

theorem odd_submodule (k:ℤ) : oddBundle.admissible (2*k+1) ∧ ¬oddBundle.admissible (2*k) := by
  constructor
  · intro d
    simp only [oddBundle,freq,zero_add,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    rcases le_or_gt 0 (k+d) with e|e
    · have a:0≤(k:ℝ)+d:=by exact_mod_cast e
      exact le_trans (by linarith) (le_abs_self _)
    · have a:(k:ℝ)+d≤-1:=by exact_mod_cast (show k+d≤ -1 by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  · intro e
    have a:=e (-k)
    norm_num [oddBundle,freq] at a

theorem internal_change (D:BundleGap) (k:D.Sector) (h:D.jump≠0) :
    D.translate 1 k≠k ∧ D.translate (-1) (D.translate 1 k)=k := by
  refine ⟨fun c=>?_,by rw [D.transfer_add,add_neg_cancel,D.translate_id]⟩
  have e:=congrArg Subtype.val c
  change k.val+D.jump*1=k.val at e
  exact h (by simpa using e)
end BundleGap

end UV.OpticalMoment
