import UV.MovingMass
import UV.MovingGround
import UV.ConformalGroundDensity

/-! The mass bound for the probability law of an actual normalized lowest eigenvector. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


def GroundLaw (f : ℝ → ℝ) (q : ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ (D : SourceFiniteCurvatureProfile f (deriv f)) (hq : 0<q),
    let H := radialOperator D q hq
    let E := ‖green D q hq‖⁻¹
    Continuous w ∧ (∀ r∈Ioc (0:ℝ) 1,0≤w r) ∧ (∫ r,w r ∂radialMeasure)=1 ∧
    (∃ c : ℝ,0<c ∧ Tendsto (fun r => w r /
      (profileExtension f r*exp (-2*q*profileClock (profileExtension f) r))) (𝓝[>] 0) (𝓝 c)) ∧
    ∃ v : H.domain, ‖(v:RealRadialL2)‖=1 ∧ H v=E • (v:RealRadialL2) ∧
      (∀ z : H.domain,E*‖(z:RealRadialL2)‖^2 ≤ inner ℝ (H z) (z:RealRadialL2)) ∧
      ∀ᵐ r ∂radialMeasure,(v:RealRadialL2) r^2=w r

theorem from_metric (D : SourceFiniteCurvatureProfile f (deriv f)) (hq : 0<q)
    (hb : 0<b) (hb1 : b≤1) (hw : ∀ y∈Icc (1-b) 1,(1/2:ℝ)≤f y ∧ f y≤3/2)
    (hh : 0<h) (hh1 : 2*h<1) (hm : 0<M) (hc : 0<c)
    (hu : ∀ y∈Ioc (0:ℝ) 1,f y≤M) (hl : ∀ y∈Icc h 1,c*y^2 ≤ f y)
    (hsml : ∀ y∈Ioo (0:ℝ) (2*h), f y≤M*h^2)
    (hsmall : (3*π^2/b^2+4*q^2)*(M*h^2)^2<q^2) :
    ∃ w : ℝ → ℝ, GroundLaw f q w ∧
      c/M*h^3*exp (-(2*q/c)/h) ≤ ∫ y in Icc h (2*h),w y := by
  obtain ⟨hE,ψ,η,hψ,zψ,eψ,hp,nψ,dψ,dη,⟨v,hv,he,hr⟩,lowest⟩ := ground_window D hq hb hb1 hw
  have hf := extension_continuous D
  have fp := extension_positive D
  have ht := leftSolution_tip_tendsto _ hf fp (action_positive D) hq (extension_cubic_bound D)
  obtain ⟨a,ha,hratio⟩ := optical_mode_limit D hq (inv_nonneg.mpr (norm_nonneg _))
    hψ zψ hp dψ dη
  refine ⟨fun r => profileExtension f r *ψ r^2,
    ⟨D,hq,hf.mul (hψ.pow 2),fun r h => mul_nonneg (fp _ h.1).le (sq_nonneg _),nψ,
      ⟨a^2,sq_pos_of_pos ha,?_⟩,v,hv,he,lowest,?_⟩,shell_mass hf fp hq (inv_nonneg.mpr (norm_nonneg _))
      hψ zψ eψ hp nψ dψ dη ht hh hh1 hm hc ?_ ?_ ?_⟩
  · apply (hratio.pow 2).congr'
    filter_upwards [self_mem_nhdsWithin] with r (h : 0<r)
    rw [mul_div_mul_left _ _ (fp _ h).ne',div_pow,leftSolution,←exp_nat_mul]
    congr 2
    push_cast
    ring
  · filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with r hr' hu'
    rw [hr',mul_pow,sq_sqrt (UV.WeightedRadialCurvatureSource.source_profile_positive D hu').le,
      profileExtension_eq f ⟨hu'.1.le,hu'.2⟩]
  · intro y hy
    rw [profileExtension_eq f ⟨hy.1.le,hy.2⟩]
    exact hu _ hy
  · intro y hy
    rw [profileExtension_eq f ⟨hh.le.trans hy.1,hy.2⟩]
    exact hl _ hy
  · intro y hy
    have h1 := (fp _ hy.1).le
    have h2 : profileExtension f y ≤ M*h^2 := by
      rw [profileExtension_eq f ⟨hy.1.le,(hy.2.trans hh1).le⟩]
      exact hsml _ hy
    exact lt_of_le_of_lt (mul_le_mul hE (pow_le_pow_left₀ h1 h2 2)
      (sq_nonneg _) (by positivity)) hsmall

end UV.MovingCollar
