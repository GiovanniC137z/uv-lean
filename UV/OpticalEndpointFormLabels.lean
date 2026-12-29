import UV.OpticalEndpointFormBasisWave
import UV.OpticalEndpointFormPoisson

/-! Signed Fourier labels and the precise two species of Fock modes. The auxiliary ordering fixes the CAR signs. Both charges translate by the same reciprocal vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

structure Signed (n:ℕ) where
  species:Bool
  mode:Mode n
  deriving Countable

variable {n:ℕ}

instance signedOrder:LinearOrder (Signed n):=
  LinearOrder.lift' _ (Countable.exists_injective_nat (Signed n)).choose_spec

def translateMode (k:NonzeroMode):Signed n≃Signed n where
  toFun i:=⟨i.species,i.mode.1,i.mode.2-k.val⟩
  invFun i:=⟨i.species,i.mode.1,i.mode.2+k.val⟩
  left_inv i:=by simp
  right_inv i:=by simp

def signedUnit (i:Signed n):ℝ:=if i.species then -1 else 1
theorem unit_le (i:Signed n): |signedUnit i|≤1:=by unfold signedUnit;split <;> norm_num

def species (b:Bool) (i:Mode n):Signed n:=⟨b,i⟩
theorem species_inj (b:Bool):Function.Injective (species (n:=n) b):=by
  intro x y h
  exact congrArg Signed.mode h
theorem species_disjoint (i j:Mode n):species false i≠species true j:=by
  intro h
  exact Bool.false_ne_true (congrArg Signed.species h)
theorem signs (i:Mode n):signedUnit (species false i)=1 ∧ signedUnit (species true i)= -1:=
  ⟨rfl,rfl⟩

theorem charge_translation (k:NonzeroMode) (u:SpinFrame n) (i:Signed n) (x:Mesh):
    signedUnit (translateMode k i)=signedUnit i ∧
    modeFn M u (translateMode k i).mode x=modeFn M u i.mode x*conj (M.placeWave k.val x.1):=by
  refine ⟨rfl,?_⟩
  change basisTone M (i.mode.2-k.val) x.1*u i.mode.1 x.2=_
  rw [wave_translate,modeFn,mul_right_comm]

end Band

end UV.WilsonForm
