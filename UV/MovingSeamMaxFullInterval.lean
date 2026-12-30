import UV.MovingSeamMaxRoot
import UV.MovingSeamMaxLocalized

/-! The unnumbered maximal inequality in the moving-seam proof. Its constant depends only on s. Spatial derivatives may be unbounded at either wall provided the stated Lˢ cost is finite. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace CWeight
variable (w : CWeight M.T)

def constant (s : ℝ) := (coefficient s)^s⁻¹

theorem maximal_inequality (hs : 2 ≤ s)
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))
    (hi : Integrable (fun x => |σ x|^s) f.marginalLaw) :
    MemLp (w.oscillation M φ) (ENNReal.ofReal s) (f.charged M.ht) ∧
    eLpNorm (w.oscillation M φ) (ENNReal.ofReal s) (f.charged M.ht) ≤
      ENNReal.ofReal (constant s * √M.T) *
        eLpNorm σ (ENNReal.ofReal s) f.marginalLaw := by
  have hz : 0 < s := by linarith
  have hh := w.maximal_interior f M hc d hs hi
  have hn : ∀ᵐ p ∂f.charged M.ht, 0 ≤ w.oscillation M φ p := by
    filter_upwards [w.local_limit f M hc d] with p hp
    exact ge_of_tendsto hp (Eventually.of_forall (fun n => w.oscillation_nn M (Interior.bounded_c n hc) p))
  have h1 := (coefficient_pos hs).le
  have h2 : 0 ≤ (√M.T)^s := by positivity
  have hb := mul_nonneg (mul_nonneg h1 h2) (moment_nn f.marginalLaw σ s)
  refine ⟨hh.2.lp hb hz hn hh.1, (hh.2.root hb hz hn).trans_eq ?_⟩
  rw [lp_observation _ hz hi,Real.mul_rpow (mul_nonneg h1 h2) (moment_nn ..),
    Real.mul_rpow h1 h2,Real.rpow_rpow_inv (sqrt_nonneg _) hz.ne',
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1 _) (sqrt_nonneg _))]
  rfl

theorem endpoints {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (0:ℝ) M.T))
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) M.T) (hy : y ∈ Icc (0:ℝ) M.T) :
    w.against u y - w.against u x =
      w.h y * (u y:ℂ) - w.h x * (u x:ℂ) - ∫ r in x..y, w.d r * (u r:ℂ) := by
  have h : ContinuousOn (fun r => w.d r * (u r:ℂ)) (Icc (0:ℝ) M.T) :=
    w.smooth.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hu)
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (uIcc_subset_Icc (left_mem_Icc.mpr M.ht.le) hx)).intervalIntegrable (μ:=volume))
    (h.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  unfold against
  rw [←he]
  ring

end CWeight

end UV.MovingChargedDepth.Maximal
