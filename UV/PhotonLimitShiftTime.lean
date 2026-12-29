import UV.PhotonLimitLocalTime

/-! Two different cuts compare a fixed slab with the same slab translated through h. The common intermediate slab has half-width L+h/2, and its insertion is translated through h/2. -/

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
variable (S:Cell)

variable {S:Cell} {f:ℝ→Input}
theorem Local.shift (p:S.Local f) (h:ℝ):
    Tendsto (fun L=>S.char L (f h)-S.char L (f 0)) atTop (𝓝 0):=by
  obtain ⟨t,k⟩:=p
  obtain ⟨A,B,a,b⟩:=k t le_rfl
  have x:=S.insert_shift true B (-t) (-t+h) t
  have y:=S.insert_shift false A (-(h+t)) (-t) (h+t)
  have z:=y.sub x
  rw [sub_zero] at z
  refine z.congr fun L=>?_
  simp only [insert,Bool.false_eq_true,if_false,if_true,a,b,neg_neg,Sew.width,Sew.splitTime]
  ring_nf

end Cell
end UV.PhotonLimit
