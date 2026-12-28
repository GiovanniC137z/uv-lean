import UV.OpticalEndpointThermal
import UV.PairDiracRepairHopping

/-! Exact optical scaling of every unit-direction Wilson derivative. Differentiate at the translated physical momentum before averaging over chord parameters. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable {cal : Bool} (M : Model cal)
open UV.FixedShell
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zoomSymbol (F : Spatial→E) (r : ℝ) (x : Spatial) : E :=
  M.loss r • F (M.pulse r • x)

theorem zoom_mark (F : Spatial→E) (h : ContDiff ℝ ∞ F) (r : ℝ) {n : ℕ}
    (u : Directions n) (x : Spatial) :
    mark (M.zoomSymbol F r) u x =
      (M.loss r*M.pulse r^n) • mark F u (M.pulse r • x) := by
  let A := M.pulse r • ContinuousLinearMap.id ℝ Spatial
  have f : ContDiff ℝ n F := h.of_le (by exact_mod_cast le_top)
  have g : ContDiff ℝ n (F ∘ A) := f.comp A.contDiff
  unfold mark
  change iteratedFDeriv ℝ n (M.loss r • (F ∘ A)) x _ = _
  rw [iteratedFDeriv_const_smul_apply g.contDiffAt,ContinuousMultilinearMap.smul_apply,
    A.iteratedFDeriv_comp_right f x le_rfl]
  change M.loss r • (iteratedFDeriv ℝ n F (M.pulse r • x))
    (fun i=>M.pulse r • (u i).val) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_smul]

theorem zoom_bound (F : Spatial→E) (h : ContDiff ℝ ∞ F) {n : ℕ} {D : ℝ}
    (price : ∀ (u : Directions n) (x : Spatial),‖mark F u x‖ ≤ D*exp (-(M.κ/2*‖x‖^2)))
    (r : ℝ) (u : Directions n) (x : Spatial) :
    ‖mark (M.zoomSymbol F r) u x‖ ≤ D*M.envelope r x*M.pulse r^n := by
  have a : 0≤M.pulse r:=rpow_nonneg (abs_nonneg _) _
  have b:=mul_nonneg (M.loss_nn r) (pow_nonneg a n)
  rw [M.zoom_mark F h,norm_smul,Real.norm_of_nonneg b]
  refine (mul_le_mul_of_nonneg_left (price u (M.pulse r • x)) b).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg a,mul_pow,envelope,heat,
    show -(M.κ/2*(M.pulse r^2*‖x‖^2))= -(M.κ/2*M.pulse r^2)*‖x‖^2 by ring]
  ring

def scalarSeed := twoBandSpatialHop M.g (sqrt M.κ)
def spinSeed := vhop M.g M.κ

theorem zero_symbol (hb : M.E.b=0) (r : ℝ) (x : Spatial) :
    M.zoomSymbol M.scalarSeed r x=M.symbol r x := by
  have e : 0≤M.pulse r:=rpow_nonneg (abs_nonneg _) _
  simp only [zoomSymbol,loss,scalarSeed,symbol,hb,pow_zero,one_smul,mul_one,
    twoBandSpatialHop,sq_sqrt M.hk.le,norm_smul,Real.norm_of_nonneg e]
  congr 2
  ring

theorem vector_symbol (hb : M.E.b=1) {r : ℝ} (hr : 0<r) (x : Spatial) :
    M.zoomSymbol M.spinSeed r x =
      (M.g * exp (-(M.κ*M.pulse r^2)*‖x‖^2)) • x := by
  have e:=M.pulse_pos hr
  simp only [zoomSymbol,loss,spinSeed,hb,pow_one,vhop,twoBandSpatialHop,
    sq_sqrt M.hk.le,norm_smul,Real.norm_of_nonneg e.le,smul_smul]
  rw [show -(M.κ*(M.pulse r*‖x‖)^2)= -(M.κ*M.pulse r^2)*‖x‖^2 by ring]
  rw [mul_comm (M.g * exp (-(M.κ*M.pulse r^2)*‖x‖^2)) (M.pulse r),inv_mul_cancel_left₀ e.ne']

theorem scalar_mark (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ r (u : Directions n) x,
      ‖mark (M.zoomSymbol M.scalarSeed r) u x‖≤D*M.envelope r x*M.pulse r^n := by
  obtain ⟨D,hD,w⟩:=twoBand_gaussian_mark_envelope M.g (sqrt_pos.mpr M.hk) n
  rw [sq_sqrt M.hk.le] at w
  exact ⟨D,hD,M.zoom_bound _ (twoBand_gaussian_hop_smooth _ _) w⟩

theorem spin_mark (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ r (u : Directions n) x,
      ‖mark (M.zoomSymbol M.spinSeed r) u x‖≤D*M.envelope r x*M.pulse r^n := by
  obtain ⟨D,hD,w⟩:=hop_derivatives M.hk M.g n
  exact ⟨D,hD,M.zoom_bound _ (vhop_smooth _ _)
    (fun u x=>(mark_norm _ u x).trans (w x))⟩

end Model

end UV.OpticalMoment
