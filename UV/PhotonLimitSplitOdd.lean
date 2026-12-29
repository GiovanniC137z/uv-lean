import UV.PhotonLimitSplitPanel

/-! Continuous scalar fields at the cut. The odd extension vanishes at the cut but its oriented primitive has the full scalar variance. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable (d:Panel) (z:Triple) (i:d.1) (j:Port)

variable (c:ℝ)
def oddField (x:Sample) (t:ℝ):ℝ:=(√2)⁻¹*(potential (cut d x) i j (t-c)-
  potential (cut d x) i j (c-t))

theorem odd_cont (x:Sample):Continuous (oddField d i j c x):=by
  have h:=potential_cont (cut d x) i j
  exact continuous_const.mul ((h.comp (continuous_id.sub continuous_const)).sub
    (h.comp (continuous_const.sub continuous_id)))

theorem odd_zero (x:Sample):oddField d i j c x c=0:=by simp [oddField]

def scalarAt (t:ℝ):ℝ:=if t≤c then oddField d i j c z.2.1 t else oddField d i j c z.2.2 t

theorem scalar_continuous:Continuous (scalarAt d z i j c):=
  (odd_cont d i j c z.2.1).if_le (odd_cont d i j c z.2.2)
    continuous_id continuous_const (fun _ h=>by rw [h,odd_zero,odd_zero])

theorem odd_integral (x:Sample) (t:ℝ):
    (∫ u in c..t,oddField d i j c x u)=⟪signal (cut d x) i j,flipGate |t-c|⟫:=by
  let f:=potential (cut d x) i j
  have h:=potential_cont (cut d x) i j
  have a:Continuous (fun r=>f (r-c)):=h.comp (continuous_id.sub continuous_const)
  have b:Continuous (fun r=>f (c-r)):=h.comp (continuous_const.sub continuous_id)
  rw [flipGate,real_inner_smul_right,inner_add_right,←scalar_test,←scalar_test]
  unfold oddField
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_left,
    sub_self,intervalIntegral.integral_symm 0 (c-t)]
  rcases le_total t c with p|p
  · rw [abs_of_nonpos (sub_nonpos.mpr p),neg_neg,neg_sub]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr p),neg_sub]
  ring

theorem scalar_integral (r:Bool) {k:ℝ} (hk:0<k) (t:ℝ):
    (∫ u in c..t,scalarAt d z i (scalar r) c u)=
      listen d z i (scalar r) (node hk c t none):=by
  change _=listen d z i (scalar r) (atom hk c (scalar r).2 (sideOf c t) |t-c|)
  rw [hear_atom]
  rcases le_or_gt t c with l|l
  · simp only [sideOf,decide_eq_true_eq,not_lt.mpr l,if_false,scalar]
    rw [←odd_integral]
    apply intervalIntegral.integral_congr
    intro x h
    rw [uIcc_of_ge l] at h
    exact if_pos h.2
  simp only [sideOf,decide_eq_true_eq,l,if_true,scalar]
  rw [←odd_integral]
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le l.le] at h
  rcases h.1.eq_or_lt with rfl|p
  · simp [scalarAt,odd_zero]
  exact if_neg (not_le.mpr p)

end Join
end UV.PhotonLimit
