import UV.PauliFierzKinetic

/-! The negative interaction vertices in the free-to-exact Duhamel identity. Both orders occur at a single mark. The double mark keeps the Coulomb term and both factors of the full field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def p₀ (i:Fin 3) (z:Config):=B.P i-K i z
def dmark (i:Fin 3):Wave→Wave:=diag (B.p₀ i)
def potentialF (i:Fin 3):Wave→Wave:=field (B.g x i)
def cross (i:Fin 3) (f:Wave):Wave:=
  B.dmark i (B.potentialF x i f)+B.potentialF x i (B.dmark i f)
def twice (i:Fin 3) (f:Wave):Wave:=B.potentialF x i (B.potentialF x i f)

def single (f:Wave):Wave := (B.scale:ℂ) • ∑ i,B.cross x i f
def contact (f:Wave):Wave := (-(vacuumCost x.1 x.2):ℂ) • f -
  (B.scale:ℂ) • ∑ i,B.twice x i f

variable {f:Wave}

theorem dmark_eq (i:Fin 3) (f:Wave) :
    B.dmark i f=(B.P i:ℂ) • f - diag (K i) f:=by
  funext z;simp [dmark,p₀,diag,sub_mul]

theorem dmark_test (i:Fin 3) (h:Test f):Test (B.dmark i f):=by
  rw [dmark_eq]
  exact (h.smul _).sub (h.diag (k_symbol i))

theorem potentialF_test (i:Fin 3) (h:Test f):Test (B.potentialF x i f):=h.field (B.smear x i)

theorem cross_test (h:Test f) (i:Fin 3):Test (B.cross x i f):=
  (B.dmark_test i (B.potentialF_test x i h)).add (B.potentialF_test x i (B.dmark_test i h))

theorem twice_test (h:Test f) (i:Fin 3):Test (B.twice x i f):=
  B.potentialF_test x i (B.potentialF_test x i h)

theorem single_test (h:Test f):Test (B.single x f):=
  (test_sum _ (B.cross_test x h)).smul _

theorem contact_test (h:Test f):Test (B.contact x f):=
  (h.smul _).sub ((test_sum _ (B.twice_test x h)).smul _)

theorem dket (i:Fin 3) (h:Test f): (B.dmark_test i h).ket=B.drift i h.ket:=by
  simp only [drift,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    DualAction.apply,←Test.ket_real,←Test.ket_sub]
  exact Test.ket_eq _ _ (B.dmark_eq i f)

theorem pket (i:Fin 3) (h:Test f): (B.potentialF_test x i h).ket=B.potential x i h.ket:=by
  simp only [potential,LinearMap.add_apply,DualAction.apply,←Test.ket_add]

theorem cket (i:Fin 3) (h:Test f): (B.cross_test x h i).ket=
    B.drift i (B.potential x i h.ket)+B.potential x i (B.drift i h.ket):=by
  rw [←B.dket i h,←B.pket x i h,←dket,←pket,←Test.ket_add]

theorem tket (i:Fin 3) (h:Test f): (B.twice_test x h i).ket=
    B.potential x i (B.potential x i h.ket):=by
  rw [←B.pket x i h,←pket]

end Charge

end UV.PauliFierz
