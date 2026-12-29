import UV.PhotonLimitBoundaryDiff
import UV.PhotonLimitBoundaryGrowth

/-! Asymptotic unit overlap of the two normalized vacuum preparations at arbitrary fixed offsets. -/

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

open Sew
theorem gain_limit (a b:ℝ):Tendsto (fun x=>S.gain (x+a) (x+b)) atTop (𝓝 1):=by
  obtain ⟨C,h⟩:=S.growth
  obtain ⟨p,v⟩:=h.inc ((b-a)/2)
  have l:=v.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have r:=v.comp (tendsto_atTop_add_const_right atTop ((a+b)/2) tendsto_id)
  have t:=((l.sub r).div_const (2:ℝ)).rexp
  rw [sub_self,zero_div,exp_zero] at t
  refine t.congr fun x=>?_
  simp only [Function.comp_apply,id_eq,gain,width]
  rw [show x+a+(b-a)/2=(x+a+(x+b))/2 by ring,
    show x+(a+b)/2+(b-a)/2=x+b by ring,show x+(a+b)/2=(x+a+(x+b))/2 by ring]
  congr 1
  ring

theorem later (t:ℝ):∀ᶠ x:ℝ in atTop,0≤x+t:=by
  filter_upwards [eventually_ge_atTop (-t)] with x h
  linarith

theorem vacuum_shift (b:Bool) (A:Face S) (a d v:ℝ):
    Tendsto (fun x=>S.readSide b A (x+a) (x+v)-S.readSide b A (x+d) (x+v))
      atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t:=((S.gain_limit a d).const_mul (2:ℝ)).const_sub (2:ℝ)
  rw [mul_one,sub_self] at t
  have u:=t.sqrt
  rw [sqrt_zero] at u
  refine squeeze_zero' (.of_forall fun _=>norm_nonneg _) ?_ u
  filter_upwards [later a,later d,later v] with x p q r
  exact (le_sqrt_of_sq_le (S.displacement b A p q r))

end Cell
end UV.PhotonLimit
