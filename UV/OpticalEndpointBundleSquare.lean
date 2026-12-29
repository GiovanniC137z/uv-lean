import UV.OpticalEndpointBundlePoint

/-! The product of the supremum and the integral of the Gaussian image sum costs the correct power, including a derivative at both ends. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

def rowConstant := M.widenPrice*M.broad_images.choose*M.widenPrice*(Measure.count (α:=Slot)).real univ
def spatialConstant := M.rowConstant*M.meshLaw.real univ

theorem rowConstant_nn : 0≤M.rowConstant :=
  mul_nonneg (mul_nonneg (mul_nonneg M.widen_nn M.broad_images.choose_spec.1) M.widen_nn)
    measureReal_nonneg

theorem spatialConstant_nn : 0≤M.spatialConstant :=
  mul_nonneg M.rowConstant_nn measureReal_nonneg

namespace Widened
variable {M} {p:M.Path} {a:ℝ} {F:SpinLift} (q:M.Widened p a F) (hi:M.inside p)
include q hi

theorem row {t:ℝ} (ht:t∈Ioc 0 M.T) (x:Mesh) :
    (∫ y,‖M.periodize F t x y‖^2 ∂M.meshLaw)≤a^2*M.rowConstant*M.demand p t := by
  let D:=a*(M.widenPrice*M.broad_images.choose)
  have h:=M.rowConstant_nn
  have t0:=M.clip_self (Ioc_subset_Icc_self ht)
  have r:p.val t∈Ioc (0:ℝ) 1:=⟨p.property _ (Ioc_subset_Icc_self ht),hi _ (Ioc_subset_Icc_self ht)⟩
  let Z:=D*(M.pulse (p.val t))⁻¹^(3+M.E.b)
  let U:=M.images (4*M.lapseAt p t) x.1
  have u:=M.image_i (mul_pos (by norm_num: (0:ℝ)<4) (M.lapseAt_pos p t)) x.1
  calc
    _≤ ∫ y:Mesh,Z*(a*M.spreadRate (p.val t)*U y.1) ∂M.meshLaw:=by
      apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
        (((u.comp_fst (Measure.count (α:=Slot))).const_mul _).const_mul _)
      refine ae_of_all _ fun y=>?_
      have k:=q.point hi t x y
      have l:=q.price t x y
      rw [t0] at k l
      simp only [pow_two]
      exact mul_le_mul k l (norm_nonneg _) ((norm_nonneg _).trans k)
    _=a^2*M.rowConstant*(M.pulse (p.val t))⁻¹^(3+2*M.E.b):=by
      rw [integral_const_mul,integral_const_mul,integral_fun_fst U,
        show (∫ y,U y ∂M.cellLaw)=1 from M.image_mass
          (mul_pos (by norm_num: (0:ℝ)<4) (M.lapseAt_pos p t)) _,smul_eq_mul,mul_one,
        show 3+2*M.E.b=3+M.E.b+M.E.b by omega,pow_add _ (3+M.E.b)]
      unfold Z D spreadRate rowConstant
      ring
    _≤_:=mul_le_mul_of_nonneg_left (M.spread_invoice r) (by positivity)

end Widened

end Model

end UV.OpticalMoment
