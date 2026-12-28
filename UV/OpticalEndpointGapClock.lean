import UV.OpticalEndpointGapMinimum
import UV.OpticalEndpointAngular

/-! The inverse square of the actual path minimum is controlled by the angular clock and the square of the random Hölder constant. -/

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
variable {cal : Bool} (M : Model cal)

open Gap
def tipScale := M.T*(shrink*widthScale)^3/256

theorem tipScale_pos : 0<M.tipScale := by
  have t:=M.ht
  have s:=shrink_pos
  have w:=widthScale_pos
  unfold tipScale;positivity

theorem cell_spend {p:M.Path} (hp:Gap.envelope p≠⊤) (b:least p≤1) (h:rough p≤peak p) :
    M.tipScale*peak p^2 ≤ M.clock p M.T := by
  obtain ⟨n,k,hk,l,u⟩:=tip_cell M.ht p hp b h
  have a:=grid_mem M.ht (Nat.le_of_lt hk)
  have z:=grid_mem M.ht (Nat.succ_le_of_lt hk)
  have i:=step_pos M.ht n
  have d : grid M.T n k ≤ grid M.T n (k+1) := sub_nonneg.mp (by rw [grid_length];exact i.le)
  have w:=least_pos M.ht p
  have o:=widthScale_pos
  have r:=shrink_pos
  have b₀ := M.speed_int p (left_mem_Icc.mpr M.ht.le) (right_mem_Icc.mpr M.ht.le)
  have y := intervalIntegral.integral_mono_interval a.1 d z.2 (ae_of_all _ fun _=>by positivity) b₀
  have x := intervalIntegral.integral_mono_on d
    (intervalIntegrable_const (c:=((2*least p)⁻¹)^8) enorm_ne_top) (M.speed_int p a z)
    (fun t ht=>pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity)
      (p.property t ⟨a.1.trans ht.1,ht.2.trans z.2⟩)).mpr (u t ht)) _)
  rw [intervalIntegral.integral_const,smul_eq_mul,grid_length,step] at x
  apply le_trans _ (x.trans y)
  have g:=M.ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3) g.le) (by positivity))
  unfold peak tipScale
  apply le_of_eq
  field_simp
  ring

theorem tip_estimate (p:M.Path) (hp:Gap.envelope p≠⊤) (hi:M.inside p) :
    peak p^2≤rough p^2+M.tipScale⁻¹*M.clock p M.T := by
  obtain ⟨t,h,e,_⟩:=least_attained M.ht p
  have a:=M.tipScale_pos
  rcases le_total (peak p) (rough p) with l|l
  · exact (pow_le_pow_left₀ (peak_pos M.ht p).le l _).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr a.le) (M.clock_pos p)))
  · exact ((le_inv_mul_iff₀ a).mpr (M.cell_spend hp (e.trans_le (hi _ h)) l)).trans
      (le_add_of_nonneg_left (sq_nonneg _))

end Model

end UV.OpticalMoment
