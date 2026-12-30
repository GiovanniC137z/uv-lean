import UV.CriticalWilsonLogIdeal

/-! Operator composition with a square-summable table is a continuous bilinear map. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def times : Op I →L[ℂ] HSKernel I →L[ℂ] HSKernel I :=
  let L : Op I →ₗ[ℂ] HSKernel I →ₗ[ℂ] HSKernel I :=
    { toFun := fun T => {
        toFun := act T
        map_add' := fun a b => injective (by simp only [map_add,act_op,mul_add])
        map_smul' := fun z a => injective (by
          simp only [map_smul,act_op,mul_smul_comm,RingHom.id_apply]) }
      map_add' := fun S T => by
        ext a : 1
        exact injective (show op (act (S+T) a) = op (act S a + act T a) by
          simp only [act_op,map_add,add_mul])
      map_smul' := fun z T => by
        ext a : 1
        exact injective (show op (act (z • T) a) = op (z • act T a) by
          rw [act_op,map_smul,act_op]
          rfl) }
  L.mkContinuous₂ 1 (fun T a => by simpa only [one_mul] using act_norm T a)

theorem times_op (T : Op I) (a : HSKernel I) : op (times T a) = T * op a := act_op T a

theorem times_norm (T : Op I) (a : HSKernel I) : ‖times T a‖ ≤ ‖T‖*‖a‖ := act_norm T a

theorem times_mul (T S : Op I) (a : HSKernel I) :
    times (T*S) a = times T (times S a) :=
  injective (by simp only [times_op,mul_assoc])


end UV.CriticalWilson.LogDeficit
