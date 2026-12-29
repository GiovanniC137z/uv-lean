import UV.PhotonLimitAerialFace

/-! Pairing signed nonzero reciprocal sites, without choosing a preferred orientation on the plane. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


def rev (k:Mode):Mode:=⟨-k.val,neg_ne_zero.mpr k.property⟩
@[simp] theorem rev_rev (k:Mode):rev (rev k)=k:=Subtype.ext (neg_neg _)
theorem rev_p (R:ℝ) (k:Mode):p R (rev k)= -p R k:=by
  ext i
  simp [p,rev,orderedTorusMomentum]
theorem rev_freq (R:ℝ) (k:Mode):freq R (rev k)=freq R k:=by
  rw [freq,rev_p,norm_neg];rfl
theorem distinct (k:Mode):rev k≠k:=by
  intro b
  have u:=rev_p 1 k
  rw [b] at u
  have v:p 1 k=0:=by
    exact (smul_eq_zero.mp (show (2:ℝ) • p 1 k=0 by rw [two_smul,←sub_neg_eq_add,←u,sub_self])).resolve_left (by norm_num)
  have t:=freq_pos (by norm_num: (0:ℝ)<1) k
  rw [freq,v,norm_zero] at t
  exact lt_irrefl _ t

def opposite:Equiv.Perm Mode:=⟨rev,rev,rev_rev,rev_rev⟩

theorem phase_rev (R:ℝ) (k:Mode) (y:Spatial):
    Vacuum.harmonic R (rev k) y=conj (Vacuum.harmonic R k y):=by
  rw [Vacuum.harmonic,rev_p,Vacuum.harmonic,spatialWave,spatialWave,inner_neg_left,←Complex.exp_conj]
  simp

theorem phase_neg (R:ℝ) (k:Mode) (y:Spatial):
    Vacuum.harmonic R k (-y)=conj (Vacuum.harmonic R k y):=by
  rw [←phase_rev,Vacuum.harmonic,Vacuum.harmonic,rev_p,spatialWave,spatialWave,inner_neg_left,inner_neg_right]


end Cell
end UV.PhotonLimit
