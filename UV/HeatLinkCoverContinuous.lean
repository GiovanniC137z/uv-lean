import UV.HeatLinkCoverVolume
import UV.HeatLinkCoverAction

/-! Radial domination makes the row a norm-continuous L²-valued function. Consequently the chosen inverse remainder is jointly continuous at every spin entry. -/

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

namespace Radial
variable {C s : ℝ} (G : Radial C s)

def Joint := ∀ i j : Fin 4, Continuous (fun p : V × V => G.val (p.1,i) (p.2,j))

theorem trail (x y : SpinPoint) {D : ℝ} (h : ‖x.1‖ ≤ D) :
    ‖G.val x y‖ ≤ C * exp (s*D)*fade s y.1 := by
  apply (G.cost x y).trans
  rw [mul_assoc,fade,fade,←exp_add]
  apply mul_le_mul_of_nonneg_left _ G.nn
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left ((norm_sub_norm_le y.1 x.1).trans'
    (sub_le_sub_left h _)) G.pos.le]

theorem delta (x z : SpinPoint) :
    ‖G.kernel.row x-G.kernel.row z‖^2 =
      ∫ y,‖G.val x y-G.val z y‖^2 ∂μ₀ := by
  rw [WilsonKernel.l2_norm_square]
  apply integral_congr_ae
  filter_upwards [G.kernel.row_coe x,G.kernel.row_coe z,
    Lp.coeFn_sub (G.kernel.row x) (G.kernel.row z)] with y ha hb hc
  rw [hc,Pi.sub_apply,ha,hb,←map_sub,Complex.norm_conj]
  rfl

theorem row_cont (h : G.Joint) (i : Fin 4) :
    Continuous (fun x : V => G.kernel.row (x,i)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let D := ‖z‖+1
  let F := fun (x : V) (y : SpinPoint) => ‖G.val (x,i) y-G.val (z,i) y‖^2
  have w : Tendsto (fun x => ∫ y,F x y ∂μ₀) (𝓝 z) (𝓝 (∫ _ : SpinPoint,(0:ℝ) ∂μ₀)) := by
    let B := 2*C*(2*(C*exp (s*D)))
    apply tendsto_integral_filter_of_dominated_convergence (F:=F)
      (f:=fun _ => (0:ℝ)) (fun y : SpinPoint => B*fade s y.1)
    · have u (x : V) : Measurable (fun y => G.val (x,i) y) :=
        G.measurable.comp (measurable_const.prodMk measurable_id)
      exact Eventually.of_forall fun x => (((u x).sub (u z)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (show ‖z‖ < D from
        lt_add_one _))] with x hx
      filter_upwards with y
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
      have u := norm_sub_le (G.val (x,i) y) (G.val (z,i) y)
      have h₁ : ‖G.val (x,i) y-G.val (z,i) y‖ ≤ 2*C := by
        rw [two_mul]; exact u.trans (add_le_add (G.kernel.bounded _ _) (G.kernel.bounded _ _))
      have h₂ := u.trans (add_le_add (G.trail (x,i) y (D:=D) hx.le)
        (G.trail (z,i) y (D:=D) (lt_add_one _).le))
      exact (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (by norm_num) G.nn)).trans_eq
        (by unfold B; ring)
    · exact ((fade_int G.pos).comp_fst _).const_mul _
    filter_upwards with y
    have r : Continuous (fun x => G.val (x,i) y) :=
      (h i y.2).comp (continuous_id.prodMk (continuous_const (y:=y.1)))
    simpa only [F,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      using ((r.tendsto z).sub (tendsto_const_nhds (x:=G.val (z,i) y))).norm.pow 2
  rw [integral_zero] at w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [F,←G.delta,sqrt_sq (norm_nonneg _),sqrt_zero] using w.sqrt

theorem rest_cont (h : G.Joint) (r : G.kernel.Anti) (hv : 0 < v) (i j : Fin 4) :
    Continuous (fun p : V × V => G.kernel.rest r hv (p.1,i) (p.2,j)) :=
  continuous_const.mul ((h i j).neg.add (((G.row_cont h i).comp continuous_fst).inner
    ((G.kernel.inv r hv).continuous.comp (((G.row_cont h j).comp continuous_snd).neg))))

end Radial

end UV.SlabPhoton.Cover
