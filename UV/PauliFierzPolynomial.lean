import UV.PauliFierzMarks

/-! The exact charge polynomial including both mixed terms in the kinetic square. The two negative vertices are used in the semigroup expansion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable {f:Wave}

theorem single_act (h:Test f):
    (B.single_test x h).ket=B.scale • ∑ i,
      (B.drift i (B.potential x i h.ket)+B.potential x i (B.drift i h.ket)):=by
  simp_rw [←B.cket x _ h]
  rw [←ket_sum,←Test.ket_real]

theorem contact_act (h:Test f):
    (B.contact_test x h).ket= -(vacuumCost x.1 x.2) • h.ket -
      B.scale • ∑ i,B.potential x i (B.potential x i h.ket):=by
  simp_rw [←B.tket x _ h]
  rw [←ket_sum,←Test.ket_real,←Test.ket_real,←Test.ket_sub]
  apply Test.ket_eq
  rw [contact,Complex.ofReal_neg]

theorem velocity_sq (i:Fin 3) (z:D):
    B.velocity x e i (B.velocity x e i z) =
      B.drift i (B.drift i z) -
      e • (B.drift i (B.potential x i z)+B.potential x i (B.drift i z))+
      e^2 • B.potential x i (B.potential x i z):=by
  simp only [velocity,LinearMap.sub_apply,LinearMap.smul_apply,←Complex.coe_smul,map_sub,map_smul,
    Complex.ofReal_pow]
  module

theorem splitting (h:Test f):
    B.H x e h.ket - B.H x 0 h.ket =
      -(e • (B.single_test x h).ket+ e^2 • (B.contact_test x h).ket):=by
  rw [H_act,H_act,single_act B x h,contact_act B x h]
  simp only [velocity_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,shift,
    zero_smul,zero_pow (by norm_num:2≠0),zero_mul,add_zero,sub_zero]
  module

end Charge

end UV.PauliFierz
