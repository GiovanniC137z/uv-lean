import UV.PhotonLimitSplitPanel

/-! The transverse oscillator is continuous across the cut. At zero time only the shared Gaussian survives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable (d:Panel) (z:Triple) (i:d.1) (l:Ray)

variable {k:ℝ} (hk:0<k) (c:ℝ)
def vibration (s:ℝ) (x y:Sample):ℝ:=
  ⟪signal (cut d x) i (ray l),spine hk s⟫+⟪signal (cut d y) i (ray l),fresh hk s⟫

def vectorAt (t:ℝ):ℝ:=listen d z i (ray l) (node hk c t (some l.2))

theorem vector_eval (t:ℝ):
    vectorAt d z i l hk c t=
    if t≤c then vibration d i l hk |t-c| z.1 z.2.1
    else vibration d i l hk |t-c| z.1 z.2.2:=by
  change listen d z i (ray l) (atom hk c (ray l).2 (sideOf c t) |t-c|)=_
  rw [hear_atom]
  rcases le_or_gt t c with p|p
  · simp [ray,vibration,sideOf,p,not_lt.mpr p]
  simp [ray,vibration,sideOf,p,not_le.mpr p]

theorem vector_continuous:Continuous (vectorAt d z i l hk c):=by
  have b (x:Sample):Continuous (fun t=>vibration d i l hk |t-c| z.1 x):=by
    have m:Continuous (fun t:ℝ=>|t-c|):=(continuous_id.sub continuous_const).abs
    exact (continuous_const.inner (𝕜:=ℝ) ((spine_cont hk).comp m)).add
      (continuous_const.inner (𝕜:=ℝ) ((fresh_cont hk).comp m))
  rw [funext (vector_eval d z i l hk c)]
  apply (b _).if_le (b _) continuous_id continuous_const
  intro x h
  change x=c at h
  simp [h,vibration,fresh_zero]

end Join
end UV.PhotonLimit
