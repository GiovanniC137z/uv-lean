import UV.HeatLinkCoverColumns
import UV.ContinueTwoBandFourierCycles

/-! Turning a pointwise sewn equation on a finite cell into an inverse identity on the entire Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

open SlabKernel
variable [IsFiniteMeasure μ] (K J : SlabKernel.Bounded X) {v : ℝ}

theorem row_integral (x : X) (f : Lp ℂ 2 μ) :
    Integrable (fun y => K.val x y * f y) μ :=
  ((Lp.memLp f).integrable (by norm_num)).bdd_mul'
    (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => K.bounded x y)

theorem sewn_eq
    (h : ∀ x y, (v:ℂ)*J.val x y + ((v⁻¹:ℝ):ℂ)*K.val x y +
      (sew μ K J).val x y = 0) (f : Lp ℂ 2 μ) :
    (v:ℂ) • operator μ J f + ((v⁻¹:ℝ):ℂ) • operator μ K f +
      operator μ K (operator μ J f) = 0 := by
  change _ + (operator μ K * operator μ J) f = _
  rw [←sew_operator]
  let p := (v:ℂ) • operator μ J f
  let q := ((v⁻¹:ℝ):ℂ) • operator μ K f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (p+q) (operator μ (sew μ K J) f),Lp.coeFn_add p q,
    Lp.coeFn_smul (v:ℂ) (operator μ J f),Lp.coeFn_smul ((v⁻¹:ℝ):ℂ) (operator μ K f),
    operator_coe μ J f,operator_coe μ K f,operator_coe μ (sew μ K J) f,
    Lp.coeFn_zero ℂ 2 μ] with x hx ha hp hq hj hk hr hz
  have i := (row_integral J x f).const_mul (v:ℂ)
  have j := (row_integral K x f).const_mul ((v⁻¹:ℝ):ℂ)
  have u : Integrable (fun y => (v:ℂ) * (J.val x y * f y) +
      ((v⁻¹:ℝ):ℂ) * (K.val x y * f y)) μ := i.add j
  change (p+q+operator μ (sew μ K J) f) x = _
  rw [hx,Pi.add_apply,ha,Pi.add_apply,hz,Pi.zero_apply]
  unfold p q
  rw [hp,hq,Pi.smul_apply,Pi.smul_apply,hj,hk,hr,smul_eq_mul,smul_eq_mul,
    ←integral_const_mul,←integral_const_mul,←integral_add i j,
    ←integral_add u (row_integral (sew μ K J) x f)]
  simp only [←mul_assoc,←add_mul,h,zero_mul,integral_zero]

theorem resolved (hv : 0 < v) (sk : (operator μ K).adjoint = -operator μ K)
    (h : ∀ x y, (v:ℂ)*J.val x y + ((v⁻¹:ℝ):ℂ)*K.val x y +
      (sew μ K J).val x y = 0) (f : Lp ℂ 2 μ) :
    massiveInverse hv sk f = v⁻¹ • f + operator μ J f := by
  have k : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have r : massShift v (operator μ K) (v⁻¹ • f + operator μ J f) = f := by
    rw [massShift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,←Complex.coe_smul v⁻¹ f,smul_add,Complex.ofReal_inv,
      smul_inv_smul₀ k,map_add,map_smul]
    have a := sewn_eq K J h f
    rw [Complex.ofReal_inv] at a
    rw [add_assoc,←add_assoc ((v:ℂ) • _),a,add_zero]
  exact (congrArg (massiveInverse hv sk) r.symm).trans (inverse_identities hv sk _).1

end UV.SlabPhoton.Cover
