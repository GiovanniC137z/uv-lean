import UV.ExchangeDepthResolvent

/-! Uniform tilted estimate for each shifted heat. The shift provides a bounded generator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.shiftedRadialInverse UV.OpticalPairVolume.shiftMultiplier
  UV.OpticalPairVolume.green_spectrum UV.OpticalPairVolume.shift_cont from UV.NeutralTipPositiveHeat
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

theorem shift_formula {a t : ℝ} (ha : 0<a) (ht : 0<t) :
    cfc (inverseHeat t) (complexNeutralGreen+a⁻¹ • (1:SpectralOp)) =
      exp (-(a*t)) • NormedSpace.exp ℝ ((a^2*t) • shifted a) := by
  let D : SpectralOp := (a^2*t) • UV.OpticalPairVolume.shiftedRadialInverse a
  let g := fun x : ℝ => x+a⁻¹
  let k := fun x : ℝ => (a^2*t)*UV.OpticalPairVolume.shiftMultiplier a x
  let G := complexNeutralGreen
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have sg : ContinuousOn g (spectrum ℝ G) := by dsimp [g]; fun_prop
  have sk : ContinuousOn k (spectrum ℝ G) := continuousOn_const.mul (UV.OpticalPairVolume.shift_cont ha.le)
  have gd : cfc g G=G+a⁻¹ • (1:SpectralOp) := by
    change cfc (fun x => id x+a⁻¹) G=G+a⁻¹ • (1:SpectralOp)
    rw [cfc_add (a:=G) id (fun _ => a⁻¹) continuousOn_id continuousOn_const,cfc_const _ G sa]
    change cfc (fun x : ℝ => x) G + _ = _
    rw [cfc_id' ℝ G sa,Algebra.algebraMap_eq_smul_one]
  have kd : cfc k G=D := by
    unfold k
    rw [cfc_const_mul _ _ _ (UV.OpticalPairVolume.shift_cont ha.le)]
    rfl
  have cexp : ContinuousOn (fun x => exp (k x)) (spectrum ℝ G) :=
    continuous_exp.continuousOn.comp sk (mapsTo_image _ _)
  have t_eq : cfc (inverseHeat t) (G+a⁻¹ • (1:SpectralOp)) =
      exp (-(a*t)) • NormedSpace.exp ℝ D := by
    rw [←gd,←kd,←CFC.real_exp_eq_normedSpace_exp (cfc_predicate k G),
      ←cfc_comp' (inverseHeat t) g G ?_ sg,←cfc_comp' exp k G continuous_exp.continuousOn sk,
      ←cfc_const_mul _ _ _ cexp]
    · apply cfc_congr
      intro x hx
      have pos : 0<x+a⁻¹ := add_pos_of_nonneg_of_pos (UV.OpticalPairVolume.green_spectrum _ hx) (inv_pos.mpr ha)
      dsimp only [Function.comp_apply,g,k]
      rw [inverseHeat_positive_energy pos ht,←exp_add]
      congr 1
      dsimp [UV.OpticalPairVolume.shiftMultiplier]
      have den : 0<1+a*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (UV.OpticalPairVolume.green_spectrum _ hx))
      have hax : 1+x*a≠0 := by rw [mul_comm x a]; exact den.ne'
      field_simp [ha.ne',pos.ne',den.ne',hax]
      ring_nf
      have eq := mul_inv_cancel₀ hax
      rw [add_mul,one_mul] at eq
      linarith only [eq]
    · exact (UV.SeamResummed.heat_diff t).continuous.continuousOn
  exact t_eq

theorem tilt_exponential (D : SpectralOp) (b c : ℝ)
    (bd : ∀ f, ‖tilt b (radialRealPart (D f))‖ ≤ c*‖tilt b (radialRealPart f)‖)
    (hc : 0≤c) (f : RadialL2) :
    ‖tilt b (radialRealPart (NormedSpace.exp ℝ D f))‖ ≤ exp c*‖tilt b (radialRealPart f)‖ := by
  let P := (tilt b).comp radialRealPart
  have power (n : ℕ) : ‖P ((D^n) f)‖ ≤ c^n*‖P f‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,mul_assoc]
      exact (bd _).trans (mul_le_mul_of_nonneg_left ih hc)
  have lim := (ContinuousLinearMap.apply ℂ RadialL2 f).restrictScalars ℝ |>.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) D)
  have num := P.hasSum lim
  have den := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) c).mul_right ‖P f‖
  rw [←Real.exp_eq_exp_ℝ] at den
  apply le_of_tendsto_of_tendsto' (show Tendsto _ _ _ from num).norm den
  intro s
  change ‖∑ n ∈ s, P ((↑n.factorial:ℝ)⁻¹ • (D^n) f)‖ ≤
    ∑ n ∈ s, ((↑n.factorial:ℝ)⁻¹ • c^n)*‖P f‖
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro n _
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power n) (by positivity)

end UV.BandExchange
