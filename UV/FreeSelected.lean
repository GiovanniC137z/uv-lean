import UV.FreeUnique
import UV.FreeSlopeGraphs

/-! Discharge the minimizing-profile and quadrature inputs of the bare electromagnetic graph theorem. The incoming surface is specified solely by its action principle. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

open UV.WeightedRadialSource
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.HeatLinkGround UV.HeatLinkDeterminant UV.HeatLinkMarks

def least (f p : ℝ → ℝ) := ∀ u v, SourceFiniteCurvatureProfile u v →
  curvatureAction f (deriv p) 1 ≤ curvatureAction u (deriv v) 1

theorem least_exists : ∃ f p, SourceFiniteCurvatureProfile f p ∧ least f p := by
  obtain ⟨a,H,_⟩ := normalized
  refine ⟨best a,tangent a,best_admissible H,fun u v D => ?_⟩
  rw [attains H]
  exact free_bound D H

theorem selected {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p)
    (hm : least f p) (H : normal C) :
    curvatureAction f (deriv p) 1 = 2*√C ∧
    EqOn f (best C) (Icc 0 1) ∧ EqOn p (tangent C) (Icc 0 1) ∧
    ∀ t>0,f (depth C t)=FreeSlopeTip.profile C t := by
  have he := (hm _ _ (best_admissible H)).trans_eq (attains H)
  have hh := le_antisymm he (free_bound D H)
  obtain ⟨hf,hp⟩ := best_unique D H hh
  refine ⟨hh,hf,hp,?_⟩
  intro t ht
  have h : depth C t≤1 :=
    ge_of_tendsto H.2 ((eventually_ge_atTop t).mono fun _ hu => (length_inc H.1).monotone hu)
  exact (hf (show depth C t∈Icc (0:ℝ) 1 from ⟨(depth_pos H.1 ht).le,h⟩)).trans (best_param H t ht)

theorem bare_graphs {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (h : least f p)
    (J : UV.ChargedBridge.AngularCharge) (b : NormalReciprocalBasis) {m κ : ℝ}
    (hm : 0<m) (hκ : 0<κ) :
    let q := UV.HeatLinkGround.charge J
    let H := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ→ℝ) (x : H.domain), ‖(x:RealRadialL2)‖=1 ∧ H x=‖G‖⁻¹ • (x:RealRadialL2) ∧
      (∀ᵐ r ∂radialMeasure,(x:RealRadialL2) r=u r) ∧
      (∀ v : H.domain, ‖G‖⁻¹*‖(v:RealRadialL2)‖^2 ≤ inner ℝ (H v) (v:RealRadialL2)) ∧
      let ρ := massDensity b m κ u
      let Z := ∫ r,ρ r ∂radialMeasure
      0<Z ∧ Integrable ρ radialMeasure ∧ (∫ r,ρ r/Z ∂radialMeasure)=1 ∧
      ∀ a : ElectricOrders.Pattern b, Integrable (fun r => (ρ r/Z)*∑' y,‖a.term m (sqrt (κ*r)) r y‖) radialMeasure := by
  obtain ⟨a,H,_⟩ := normalized
  exact minimizing_graphs D H.1 (selected D h H).2.2.2 J b hm hκ

end UV.FreeSlope
