import UV.HeatLinkCoverDecay

/-! The inverse of the conjugated operator exists for each bounded Lipschitz weight, with norm at most 2/v uniformly in its range. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)
variable (hp : LatticePeriodic b A) (hv : 0<v)

namespace Profile
variable (φ : Profile η)

def opposite : Profile η where
  nn := φ.nn
  le := φ.le
  val x := -φ.val x
  cont := φ.cont.neg
  bounded := by simpa only [abs_neg] using φ.bounded
  lip x y := by rw [neg_sub_neg,abs_sub_comm]; exact φ.lip x y

theorem undo (f : H₀) : φ.weight.act (φ.opposite.weight.act f) = f := by
  apply Lp.ext
  filter_upwards [φ.weight.act_coe (φ.opposite.weight.act f),
    φ.opposite.weight.act_coe f] with x hx hy
  rw [hx,hy,←mul_assoc]
  simp only [weight,opposite,←Complex.ofReal_mul,←exp_add,add_neg_cancel,
    exp_zero,Complex.ofReal_one,one_mul]

variable (hm : 0<m) (h : m ≤ v) (p : Profile (rate a m))
include hp hm h

theorem uniform (u : H₀) :
    ‖u‖ ≤ 2*v⁻¹*‖massShift v (p.tilt ha e hA).kernel.op u‖ :=
  (hop ha e hA).small (P:=(p.perturb ha e hA).kernel) hm h
    (anti ha e hA hp) (fun _ _ => rfl) (small a hm).le u

theorem tilted_bijective :
    Function.Bijective (massShift v (p.tilt ha e hA).kernel.op) := by
  constructor
  · intro x y he
    have r := uniform ha e hA hp hm h p (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at r
    exact sub_eq_zero.mp (norm_le_zero_iff.mp r)
  intro f
  let K := hop ha e hA
  refine ⟨p.weight.act (K.inv (anti ha e hA hp) (hm.trans_le h)
    (p.opposite.weight.act f)),?_⟩
  rw [(p.moves ha e hA).mass,Kernel.inv_right,p.undo]

theorem tilted_inverse :
    ∃ U : H₀ →L[ℂ] H₀, ‖U‖ ≤ 2*v⁻¹ ∧
      ∀ f, massShift v (p.tilt ha e hA).kernel.op (U f) = f ∧
        U (massShift v (p.tilt ha e hA).kernel.op f) = f := by
  have z := tilted_bijective ha e hA hp hm h p
  let E := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr z.1)
    (LinearMap.range_eq_top.mpr z.2)
  refine ⟨E.symm.toContinuousLinearMap,?_,fun f =>
    ⟨E.apply_symm_apply f,E.symm_apply_apply f⟩⟩
  have v0 := hm.trans_le h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have r := uniform ha e hA hp hm h p (E.symm f)
  change ‖E.symm f‖ ≤ 2*v⁻¹*‖E (E.symm f)‖ at r
  rw [E.apply_symm_apply] at r
  exact r

end Profile

end UV.SlabPhoton.Cover
