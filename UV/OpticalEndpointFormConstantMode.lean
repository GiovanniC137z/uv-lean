import UV.OpticalEndpointFormTurning

/-! The normalized scalar zero mode selects the actual (0,0) entry in the spatial kernel. Both volume normalizations are retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
open UV.FixedShell UV.OpticalMoment.AllStrength SlabKernel
variable (b:M.E.b=0) (unit:M.g=1) (r:ℝ)

abbrev zeroMode:Mode 1:=(0,0)
abbrev cw:=modeVec M Band.one zeroMode
def baseValue:ℂ:=(√M.cellSize:ℂ)⁻¹
def gate (x:Mesh):ℂ:=if x.2=0 then baseValue M else 0

theorem zero_value:⇑(cw M)=ᵐ[M.meshLaw] gate M:=by
  have o:M.momentum 0=0:=by ext i;simp [Model.momentum,orderedTorusMomentum]
  filter_upwards [(mode_mem M Band.one zeroMode).coeFn_toLp] with x a
  rw [cw,modeVec,a,modeFn,basisTone]
  by_cases h:x.2=0 <;>simp [gate,Band.one,placeWave,o,baseValue,h]
theorem zero_real (x:Mesh):conj (gate M x)=gate M x:=by
  unfold gate
  split <;>simp [baseValue]

theorem pick_slot (F:Mesh→ℂ) (a:Integrable F M.meshLaw):
    (∫ x,F x*gate M x ∂M.meshLaw)=(∫ x,F (x,0) ∂M.cellLaw)*baseValue M:=by
  have p:MemLp (gate M) ⊤ M.meshLaw:=by
    refine MemLp.of_bound ?_ ‖baseValue M‖ (.of_forall fun x=>?_ )
    · exact ((Lp.memLp (cw M)).1.congr (zero_value M))
    unfold gate;split <;>simp
  have w:Integrable (fun x=>F x*gate M x) M.meshLaw:=by
    have u:=a.mul_of_top_right p
    rw [mul_comm] at u;exact u
  rw [integral_prod _ w,←integral_mul_const]
  exact integral_congr_ae (.of_forall fun x=>by simp [integral_count,gate])

theorem constant_entry (B:Bounded Mesh):
    ⟪cw M,operator M.meshLaw B (cw M)⟫=
       (∫ x,∫ y,B.val (x,0) (y,0) ∂M.cellLaw ∂M.cellLaw)/(M.cellSize:ℂ):=by
  let F:=fun x=>∫ y,B.val x y*cw M y ∂M.meshLaw
  have a:Integrable F M.meshLaw:=
    ((Lp.memLp (operator M.meshLaw B (cw M))).integrable (by norm_num : 1≤(2:ℝ≥0∞))).congr
      (operator_coe M.meshLaw B _)
  have l (x:Mesh): F x=(∫ y,B.val x (y,0) ∂M.cellLaw)*baseValue M:=by
    have q:Integrable (B.val x) M.meshLaw:=
      (integrable_const B.bound).mono'
        (B.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun y=>B.bounded x y)
    exact (integral_congr_ae (show (fun y=>B.val x y*cw M y)=ᵐ[M.meshLaw] fun y=>B.val x y*gate M y
      from (zero_value M).mono fun y h=>by dsimp;rw [h])).trans (pick_slot M _ q)
  rw [matrix_entry]
  have z:(fun x=>F x*conj (cw M x))=ᵐ[M.meshLaw] fun x=>F x*gate M x:=
    (zero_value M).mono fun x h=>by dsimp;rw [h,zero_real]
  rw [integral_congr_ae z,pick_slot M F a]
  simp_rw [l]
  rw [integral_mul_const,mul_assoc,←sq,baseValue,inv_pow,←Complex.ofReal_pow,
    sq_sqrt M.cellSize_pos.le,div_eq_mul_inv]

end Lowest

end UV.WilsonForm
