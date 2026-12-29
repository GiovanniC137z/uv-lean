import UV.OpticalAngularVacuumPrice
import UV.RelativisticFlightVacuumInvariant

/-! The common angular floor is separated off before estimating the heat hop. It can be zero for the calibrated family or strictly positive on uniformly gapped orbits. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (δ:ℝ)
def floorBlock (n:ℕ):Form (Occupied n):=fun r x y=>
  diagonalBlock M quartic 0 e n r x y+((δ^2/r^8:ℝ):ℂ)*⟪embed _ x,embed _ y⟫

theorem floor_reg (n:ℕ):Regular (embed (fibres n)) (floorBlock M e δ n):=by
  refine (diag_reg M quartic 0 e n).add (regular_scalar (g:=fun r=>δ^2/r^8)
    (by fun_prop) (continuousOn_const.div (continuousOn_id.pow 8) ?_) ?_)
  · intro r hr
    exact (pow_pos hr.1 _).ne'
  exact fun r _=>div_nonneg (sq_nonneg _) (by positivity)

theorem floor_price (r:ℝ) (a:r∈interval) (x:Occupied n):
    M.m*number x+δ^2/r^8*‖embed _ x‖^2≤(floorBlock M e δ n r x x).re:=by
  rw [floorBlock,Complex.add_re,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact add_le_add (base_floor M quartic 0 e _ _ _ unit_le (maxwell_nn M) r a x) le_rfl

def floorPart (n:ℕ):=quartic.diagonal (embed (fibres n)) (floorBlock M e δ n)

theorem floor_principal (n:ℕ):Principal (Decay.entrance quartic n) (floorPart M e δ n):=by
  have a:=floor_reg M e δ n
  exact quartic.principal (faithful _) (total _) a.fibre a.2.2.1 a.2.2.2

theorem floor_neutral (n:ℕ):Lowest.Preserves (Lowest.zeroCharge n) (floorPart M e δ n):=by
  intro x y
  have a:=Lowest.sector_diag M quartic 0 e (n:=n) Lowest.within_net x y
  simp only [Decay.diag,Chart.diagonal] at a
  have k (x y:C (Occupied n)):floorPart M e δ n x y=
      quartic.kinetic (embed _) x y + quartic.potential (diagonalBlock M quartic 0 e n) x y +
        quartic.potential (fun r u v=>((δ^2/r^8:ℝ):ℂ)*⟪embed _ u,embed _ v⟫) x y:=by
    rw [floorPart,Chart.diagonal,add_assoc]
    refine congrArg (_+·) ?_
    have b:=((diag_reg M quartic 0 e n).fibre)
    unfold Chart.potential
    have c:=quartic.insert_int (floor_reg M e δ n).fibre x y
    have w:=quartic.insert_int b x y
    rw [←sub_eq_iff_eq_add',←integral_sub c w]
    apply integral_congr_ae
    filter_upwards with r
    simp only [floorBlock,Chart.insert,mul_add,add_sub_cancel_left]
  rw [k,k,a,add_right_inj]
  unfold Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,Lowest.zeroCharge,Lowest.keep_at,lp.inner_eq_tsum]
  refine congrArg (_*·) (congrArg (_*·) (tsum_congr fun i=>?_))
  simp only [embed_at,Lowest.cut_at]
  split <;>simp

end UV.WilsonForm.AngularVacuum
