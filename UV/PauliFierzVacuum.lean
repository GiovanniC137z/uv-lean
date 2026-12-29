import UV.PauliFierzDomain
import UV.PauliFierzCreation

/-! The normalized vacuum and its one-photon excitation in the factorial-weighted representation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def vac : Wave := fun x=> if x.length=0 then 1 else 0

theorem vac_major (N:ℕ) (a:ℝ) : Major N a 1 vac := by
  refine ⟨zero_le_one,fun x h=>if_neg (by omega),?_⟩
  rintro (_|⟨k,x⟩)
  · simp [vac,tailWeight,E,total]
  · have t:=tail_pos a (k::x)
    simpa [vac] using t.le

theorem vacuum : Test vac := by
  refine ⟨?_,fun {x y} h=>by rw [vac,vac,h.length_eq],0,1,1,zero_lt_one,vac_major ..⟩
  exact Measurable.ite (length_m (measurableSet_singleton 0)) measurable_const measurable_const

abbrev v:=vacuum.ket

theorem vac_ip {f:Wave} (h:Test f):⟪v,h.ket⟫=f []:=by
  rw [show ⟪v,h.ket⟫=⟪vec vac,vec f⟫ from rfl,vacuum.ip h,fock_integral (vacuum.inner_int h),
    tsum_eq_single 0]
  · simp [wt,sheet,vac]
  intro n hn
  have b:(fun x=>f x*conj (vac x)) =ᵐ[sheet n] 0:=by
    filter_upwards [on_sheet n] with x hx
    simp [vac,hx,hn]
  rw [integral_congr_ae b];simp

theorem v_unit : ⟪v,v⟫=1 := vac_ip vacuum
theorem v_norm : ‖v‖=1:=by
  have t:‖v‖^2=1:=(inner_self_eq_norm_sq (𝕜:=ℂ) v).symm.trans (congrArg Complex.re v_unit)
  nlinarith [norm_nonneg v]

theorem ann_vac (u:Mode→ℝ) : ann u vac=0:=by
  funext x
  simp [ann,vac]

theorem create_vac (u:Mode→ℝ) (k:Mode) (x:Config) :
    create u vac (k::x)=(u k:ℂ)*vac x:=by
  simp [create,pick,vac]
  induction x with
  | nil=>rfl
  | cons z xs ih=>simp [pick];exact ih

end UV.PauliFierz
