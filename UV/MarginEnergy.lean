import UV.MarginSmooth

/-! Use the actual weighted ground equation on every admissible profile. Only the smoothed mass, gradient error and kinetic energy are integrated. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.RadialMargin
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.WeightedRadial UV.WeightedRadialSource UV.WeightedRadialCurvatureSource
local notation "μ" => radialMeasure
variable {r q A B δ ε E z : ℝ}


variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (S : RadialGroundState f q)
include D

theorem prob_int : Integrable (fun r => f r * S.state r^2) μ :=
  (D.profile_continuous.mul (S.state_continuous.pow 2).continuousOn).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

omit D in
theorem inside : ∀ᵐ r ∂μ,r∈Ioo (0:ℝ) 1 := by
  rw [radial_measure_eq_open]
  exact ae_restrict_mem measurableSet_Ioo

theorem smoothed (hq : 0<q) (hd : 0<δ) (hd' : δ<1)
    (hz : 0<z) (heq : 2*S.energy*z^3=rate δ (q/action f p)) (h : 0<ε) :
    let B := q/action f p
    Integrable (fun r => exp (δ*B/(r^2+ε))*(f r*S.state r^2)) μ ∧
    (∫ r, exp (δ*B/(r^2+ε))*(f r*S.state r^2) ∂μ) ≤ 2*exp (δ*B/z) := by
  intro B
  have hb : 0<B := div_pos hq (action_positive D)
  let U := W δ B ε
  let L := V δ B ε
  let P := fun r => f r*S.state r^2
  let M := fun r => U r^2*P r
  let T := fun r => f r*L r^2*S.state r^2
  let Q := weightedEnergyDensity f q (fun r => U r*S.state r)
  have hU := Wc h δ B
  have hL := Vc h δ B
  have hi : Integrable M μ :=
    ((hU.pow 2).continuousOn.mul (D.profile_continuous.mul
      (S.state_continuous.pow 2).continuousOn)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : Integrable T μ :=
    ((D.profile_continuous.mul (hL.pow 2).continuousOn).mul
      (S.state_continuous.pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hQ,hiQ⟩ := weighted_ground_multiplier_identity D S U L hU hL (fun r _ => dW h _ _ r)
  have hk : (∫ r,Q r ∂μ)=S.energy*(∫ r,M r ∂μ)+∫ r,T r ∂μ := by
    convert hiQ using 1
    congr 1
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by dsimp [M,P];ring
  have ht' : ∀ᵐ r ∂μ, 2*S.energy*M r ≤ Q r-T r + 2*S.energy*exp (δ*B/z)*P r := by
    filter_upwards [inside] with r hr
    have hf := D.profile_positive r hr
    have hc : f r ≤ action f p*r^3 := (source_finite_action_bounds D ⟨hr.1.le,hr.2.le⟩).1
    have hpot := mul_le_mul_of_nonneg_right
      (cubic_potential_control (c:=q) (action_positive D) hf hr.1 hc) (sq_nonneg (U r*S.state r))
    have hx := mul_le_mul_of_nonneg_right
      (point h hr.1 hd hd' hb S.energy_positive hz heq) (mul_nonneg hf.le (sq_nonneg (S.state r)))
    have hpos := mul_nonneg hf.le (sq_nonneg (deriv (fun x => U x*S.state x) r))
    dsimp only [M,Q,T,P,weightedEnergyDensity,U,L,B] at hx hpot hpos ⊢
    linarith only [hx,hpot,hpos]
  have hsum := integral_mono_ae (hi.const_mul (2*S.energy))
    ((hQ.sub ht).add ((prob_int D S).const_mul (2*S.energy*exp (δ*B/z)))) ht'
  change (∫ r,2*S.energy*M r ∂μ) ≤ ∫ r,Q r-T r + 2*S.energy*exp (δ*B/z)*P r ∂μ at hsum
  have hsub : Integrable (fun r => Q r-T r) μ := hQ.sub ht
  have hI' : Integrable (fun r => 2*S.energy*exp (δ*B/z)*P r) μ := (prob_int D S).const_mul _
  have hqI : Integrable Q μ := hQ
  rw [integral_const_mul,integral_add hsub hI',integral_sub hqI ht,integral_const_mul,hk] at hsum
  have hm : (∫ r,P r ∂μ)=1 := S.normalized
  rw [hm] at hsum
  simp_rw [←Wsquared]
  refine ⟨hi,?_⟩
  change (∫ r,M r ∂μ) ≤ _
  exact le_of_mul_le_mul_left (by linarith only [hsum]) S.energy_positive

end UV.RadialMargin
