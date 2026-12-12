import UV.ClosedFinishJet

/-! Proposition seam-closed-uv, at the bare (order-separated) level.
This concerns the indicated hopping coefficient, not a fixed-hopping
sum or a claim about the first divergent electric order. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T d κ m : ℝ}

theorem return_vacuum_logs (hT : 0<T) (hd : 0<d) (b : TransverseMode d) (κ m e : ℝ)
    (Z : ℝ→ℝ) (z : ∀ l,0<Z l) (R : ℝ→ℝ→ℝ) (r : ∀ l,ContinuousAt (R l) 0) :
    let f := bareReturnJet hT b κ m e Z R
    let μ := returnLaw hT d κ m
    Tendsto (fun g => (log (f 0 g)-log (f 0 0))/g^2) (𝓝[≠] 0)
      (𝓝 (positiveTransform μ (fun _ => 1) (returnCost d) (e^2))) ∧
    ∀ l,Tendsto (fun g => ((log (f l g)-log (f 0 g))-(log (f l 0)-log (f 0 0)))/g^2)
      (𝓝[≠] 0) (𝓝 (connectedProbe μ (returnCost d) (returnReadout hT b) e l)) := by
  intro f μ
  have pos (l) : 0<f l 0 := by simpa [f,bareReturnJet] using z l
  have raw (l) := bare_return_order hT b κ m e Z R r l
  have calc2 (l) : bareReturnCoefficient hT b κ m e l =
      ∫ q, exp (-(e^2*returnCost d q))*cos (l*(e*returnReadout hT b q)) ∂μ :=
    integral_congr_ae (.of_forall (bare_contraction_formula hT hd b e l))
  simp only [calc2] at raw
  refine ⟨?_,normalized_hopping_return μ _ _ f e pos raw⟩
  have vac := quadratic_hopping_log (f 0) _ (pos 0) (raw 0)
  have nz : bareReturnJet hT b κ m e Z R 0 0 ≠ 0 := (pos 0).ne'
  simp only [f,zero_mul,cos_zero,mul_one,mul_div_cancel_left₀ _ nz] at vac
  simpa only [positiveTransform,one_mul] using vac

/-- A smooth real transverse mode of nonzero spatial momentum witnesses
both obstructions. Ten bare vacuum differences in u = e² give order 20.
Twelve differences of the reduced response, with its two external
couplings restored, give order 26. The formulas hold for every
positive scalar free factor and every regular higher-order remainder. -/
theorem seam_closed_uv (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m) :
    ∃ b:TransverseMode d,
    let μ := returnLaw hT d κ m
    let Y := @returnCost T d
    let L := returnReadout hT b
    ContDiff ℝ ∞ (background hT b) ∧ 0<‖orderedTorusMomentum (fun _ => d) b.winding‖ ∧
    (∀ q,⟪orderedTorusMomentum (fun _ => d) b.winding,background hT b q⟫=0) ∧
    (∀ t∉Ioo 0 T,∀ x,background hT b (t,x)=0) ∧
    IsFiniteMeasure μ ∧ Integrable (fun q => L q^2) μ ∧
    (∀ e l,Integrable (bareContraction hT b e l) μ) ∧
    (∀ e (Z : ℝ→ℝ), (∀ l,0<Z l) → ∀ R:ℝ→ℝ→ℝ, (∀ l,ContinuousAt (R l) 0) →
      let f := bareReturnJet hT b κ m e Z R
      Tendsto (fun g => (log (f 0 g)-log (f 0 0))/g^2) (𝓝[≠] 0)
        (𝓝 (positiveTransform μ (fun _ => 1) Y (e^2))) ∧
      ∀ l,Tendsto (fun g => ((log (f l g)-log (f 0 g))-(log (f l 0)-log (f 0 0)))/g^2)
        (𝓝[≠] 0) (𝓝 (connectedProbe μ Y L e l))) ∧
    (∀ e,iteratedDeriv 2 (connectedProbe μ Y L e) 0 =
      -(e^2)*positiveTransform μ (fun q => L q^2) Y (e^2)) ∧
    ¬ Integrable (fun q => Y q^10) μ ∧ ¬ Integrable (fun q => L q^2*Y q^12) μ ∧
    Tendsto (fun h => reciprocalDiff h 10 (positiveTransform μ (fun _ => 1) Y) 0 / h^10)
      (𝓝[>] 0) atTop ∧
    Tendsto (fun h => reciprocalDiff h 12 (reducedResponse μ Y L) 0 / h^12)
      (𝓝[>] 0) atTop := by
  let b := axisMode d
  refine ⟨b,?_⟩
  intro μ Y L
  obtain ⟨smooth,mom,tr,supp⟩ := background_data hT hd b
  letI : IsFiniteMeasure μ := return_finite hT hd hk hm
  obtain ⟨a,c⟩ := return_divergent_moments hT hd hk m b
  have i := return_readout_square hT hd hk hm b
  obtain ⟨my,p⟩ := return_cost_data (T:=T) hd
  have ml := return_readout_measurable hT b
  exact ⟨smooth,mom,tr,supp,inferInstance,i,bare_return_integrable hT hd hk hm b,
    fun e => return_vacuum_logs hT hd b κ m e,
    connected_probe_second μ Y L my ml (.of_forall p) i,a,c,
    closed_return_charge_orders μ Y L my ml (.of_forall p) i a c⟩

end UV.ClosedReturn
