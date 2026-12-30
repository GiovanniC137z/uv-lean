import UV.ChargedScalarDrift

/-! The neutral Friedrichs resolvent gives a classical interior solution
for each continuous forcing, including signed data. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

def V (x : ℝ) := 2/x^2

variable {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i)

theorem neutral_step {t : ℝ} (ht : 0<t) (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ u d, ∃ s : Step u d f V t, neutralRealResolvent b e he t (regularRadial f hf) =
      regularRadial u s.cont := by
  let v := neutralRealResolvent b e he t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf - v)
  let u := neutralResponse g
  have hG : neutralGreenOperator g = v :=
    neutralRealResolvent_green_identity b e he ht (regularRadial f hf)
  have hu : Continuous u := neutralResponse_continuous g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using neutralGreenOperator_coe g
  let F := fun r => t⁻¹ * (f r - u r)
  have hF : Continuous F := continuous_const.mul (hf.sub hu)
  have hgreg : ∀ᵐ r ∂radialMeasure, g r = F r := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (regularRadial f hf - v),
      Lp.coeFn_sub (regularRadial f hf) v, regularRadial_coe f hf, hrep]
      with r hgs hsub hff hv
    change (t⁻¹ • (regularRadial f hf - v)) r = _
    rw [hgs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hff, hv]
  have hU (r : ℝ) (hr : r ∈ Ioo 0 1) : u r = neutralGreenApplied F r :=
    neutralResponse_at_continuous g F hF hgreg hr
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt u (neutralGreenGradient F r) r := by
    apply (neutralGreen_solves F hF hr).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hU x hx
  have hdg (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (neutralGreenGradient F)
        ((2 / r ^ 2 + t⁻¹) * u r - t⁻¹ * f r) r := by
    have h := (neutralGreen_solves F hF hr).2
    rw [← hU r hr] at h
    convert h using 1
    dsimp only [F]
    ring
  obtain ⟨h0, h1⟩ := neutralResponse_dirichlet g
  refine ⟨u,neutralGreenGradient F,⟨hu,h0,h1,fun x hx => ⟨hdu x hx,hdg x hx⟩⟩,?_⟩
  exact Lp.ext (EventuallyEq.trans hrep (EventuallyEq.symm (regularRadial_coe u hu)))

def flowData := neutralRadialHeatData b e he

theorem euler {t : ℝ} (ht : 0<t) (f : RealRadialL2) :
    Tendsto (fun n : ℕ => (neutralRealResolvent b e he (t/n))^[n] f)
      atTop (𝓝 ((flowData b e he).heat t f)) :=
  spectralHeat_euler_limit b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le) ht.le f

end UV.NeutralGaussian
