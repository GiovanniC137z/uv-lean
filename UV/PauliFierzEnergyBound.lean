import UV.PauliFierzSoftCS

/-! The annihilation form estimate and creation norm identity on the common domain. These are consequences of the one-slot integral and the actual continuum commutator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {f:Wave} {u:Mode→ℝ}
theorem Smear.ann_estimate (p:Smear u) (a:Integrable (fun k=>u k^2/freq k) photon) (z:D):
    ‖p.down.op z‖^2≤soft u*‖root_symbol.action.op z‖^2:=by
  obtain ⟨_,h,rfl⟩:=ket_surj z
  rw [←energy_integral h,DualAction.apply,←integral_const_mul]
  change ‖vec (ann u _)‖^2≤_
  rw [(h.ann p).square]
  refine integral_mono_ae (h.ann p).sq_int
    ((slotEnergy_int h).integral_prod_right.const_mul _) ?_
  filter_upwards [(slotEnergy_int h).prod_left_ae] with y hy
  exact ann_slot a hy

theorem Smear.ccr (p:Smear u) (z:D) :
    p.down.op (p.up.op z)=p.up.op (p.down.op z)+(gram u u:ℂ) • z:=by
  obtain ⟨_,h,rfl⟩:=ket_surj z
  rw [DualAction.apply,DualAction.apply,DualAction.apply,DualAction.apply,
    ←Test.ket_scale,←Test.ket_add]
  exact Test.ket_eq _ _ (contraction p p h)

theorem Smear.creation_square (p:Smear u) (z:D):
    ‖p.up.op z‖^2=‖p.down.op z‖^2+gram u u*‖z‖^2:=by
  have e:⟪z,p.up.op (p.down.op z)⟫=⟪p.down.op z,p.down.op z⟫:=by
    rw [←inner_conj_symm,p.adj,inner_conj_symm]
  have w:⟪p.up.op z,p.up.op z⟫=
      ⟪p.down.op z,p.down.op z⟫+(gram u u:ℂ)*⟪z,z⟫:=by
    rw [p.adj,p.ccr,inner_add_right,inner_smul_right,e]
  have t:=congrArg Complex.re w
  rw [Complex.add_re,Complex.re_ofReal_mul] at t
  change RCLike.re (⟪p.up.op z,p.up.op z⟫) =
    RCLike.re (⟪p.down.op z,p.down.op z⟫)+gram u u*RCLike.re ⟪z,z⟫ at t
  simpa only [inner_self_eq_norm_sq] using t

end UV.PauliFierz
