import UV.PhotonLimitReflectSym
import UV.PhotonLimitTurnPair

/-! Reflection and simultaneous time shifts make the two-point matrix reciprocal in its spatial tests. The proof applies also at the time cut. -/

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
namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

variable (k l:Mode) (x y v w:Spatial)

theorem spot_time (t s a:ℝ):
    D.cov (S.spot k x v (a+t)) (S.spot l y w (a+s))=
      D.cov (S.spot k x v t) (S.spot l y w s):=by
  simpa only [zero_add] using
    D.time_pair (S.spot_local k x v t) (S.spot_local l y w s) a
theorem spot_diff (t s:ℝ):
    D.cov (S.spot k x v t) (S.spot l y w s)=
      D.cov (S.spot k x v (t-s)) (S.spot l y w 0):=by
  have h:=D.spot_time k l x y v w (t-s) 0 s
  rw [show s+(t-s)=t by ring,add_zero] at h
  exact h

theorem swap_nonneg {t:ℝ} (h:0≤t):
    D.cov (S.spot k x v t) (S.spot l y w 0)=D.cov (S.spot l y w t) (S.spot k x v 0):=by
  have e:=D.exchange_pair (S.spot_paired l y w h) (S.spot_paired k x v le_rfl)
  rw [neg_zero,D.symm,D.spot_diff,zero_sub,neg_neg] at e
  exact e.trans (D.symm ..)

theorem swap_any (t:ℝ):
    D.cov (S.spot k x v t) (S.spot l y w 0)=D.cov (S.spot l y w t) (S.spot k x v 0):=by
  rcases le_total 0 t with b|b
  · exact D.swap_nonneg k l x y v w b
  rw [D.symm,D.spot_diff,zero_sub,D.swap_nonneg l k y x w v (neg_nonneg.mpr b),
    D.symm,D.spot_diff,zero_sub,neg_neg]

end TimeLimit
end Cell
end UV.PhotonLimit
