import UV.TipFinishFibre
import UV.ContinueSeamClockLimit
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology

open private heat_diff from UV.NeutralTipSlabVariation

private abbrev EndC (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

private def precision (n : ℕ) := 1/((n:ℝ)+1)

private theorem approximants (f : ℝ → ℝ) (hc : Continuous f) (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc (-(n:ℝ)) n, |p.eval x-f x| < precision n :=
  exists_polynomial_near_of_continuousOn _ _ f hc.continuousOn _ (by unfold precision; positivity)

private def poly (f : ℝ → ℝ) (hc : Continuous f) (n : ℕ) := (approximants f hc n).choose

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem approx (f : ℝ → ℝ) (hc : Continuous f) (R : EndC H) (hr : IsSelfAdjoint R) :
    Tendsto (fun n => Polynomial.aeval R (poly f hc n)) atTop (𝓝 (cfc f R)) := by
  nontriviality H
  have he : Tendsto precision atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖R‖)] with n hn
  rw [dist_eq_norm,← cfc_polynomial _ R hr,← cfc_sub _ f R
    (Polynomial.continuous _).continuousOn hc.continuousOn]
  apply norm_cfc_le (by unfold precision; positivity)
  intro x hx
  have ha : |x| ≤ (n:ℝ) := (Real.norm_eq_abs _).symm.trans_le ((spectrum.norm_le_norm_of_mem hx).trans hn)
  exact ((approximants f hc n).choose_spec x (abs_le.mp ha)).le

variable (P : H →L[ℂ] Lp RadialL2 2 (volume : Measure Spatial))
  (R : EndC H) (Q : Spatial → EndC RadialL2)
  (act : ∀ v, ∀ᵐ z, P (R v) z = Q z (P v z))

include act in
private theorem project_poly (p : Polynomial ℝ) (v : H) :
    ∀ᵐ z, P (Polynomial.aeval R p v) z = Polynomial.aeval (Q z) p (P v z) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    simp only [Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
    rw [show P (a • v) = a • P v from (P.restrictScalars ℝ).map_smul a v]
    exact Lp.coeFn_smul a (P v)
  | add p q ih iq =>
    simp only [map_add,ContinuousLinearMap.add_apply]
    filter_upwards [ih v,iq v,Lp.coeFn_add (P (Polynomial.aeval R p v))
      (P (Polynomial.aeval R q v))] with z hp hq he
    rw [he,Pi.add_apply,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc]
    simp only [map_mul,Polynomial.aeval_X,ContinuousLinearMap.mul_apply]
    specialize ih (R v)
    simp only [map_mul,ContinuousLinearMap.mul_apply] at ih
    filter_upwards [ih,act v] with z ha hb
    rw [ha,hb]

include act in
/-- A free-sector inverse specified fibrewise determines the corresponding
heat transfer on every lifted displacement. No equality of heat matrix
elements is an input. -/
theorem neutral_project_cfc (hR : IsSelfAdjoint R) (hQ : ∀ z, IsSelfAdjoint (Q z))
    (f : ℝ → ℝ) (hc : Continuous f) (v : H) :
    ∀ᵐ z, P (cfc f R v) z = cfc f (Q z) (P v z) := by
  have h := P.continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp (approx f hc R hR))
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [he,ae_all_iff.mpr (fun n => project_poly P R Q act (poly f hc n) v)] with z hz hp
  apply tendsto_nhds_unique hz
  exact (((ContinuousLinearMap.apply ℂ RadialL2 (P v z)).continuous.continuousAt.tendsto.comp
    (approx f hc (Q z) (hQ z))).comp hs.tendsto_atTop).congr (fun n => (hp (s n)).symm)


/-- The continuous extension on negative spectral arguments is
irrelevant to the positive inverse. -/
def pairInverse (b : CellBasis) (z : Spatial) (m e : ℝ) : EndC RadialL2 :=
  cfc (fun x : ℝ => x/(1+2*m*max x 0)) (neutralCellCoulombInverse b z e)

open private radial_form_inverse_selfAdjoint cell_coulomb_form_positive from UV.NeutralTipCellCoulombForm

theorem pair_heat (b : CellBasis) (e : ℝ) {m t : ℝ} (hm : 0<m) (ht : 0<t) (z : Spatial) :
    cfc (inverseHeat t) (pairInverse b z m e) =
      exp (-(2*m*t)) • neutralCellCoulombHeat b z e t := by
  have h : IsSelfAdjoint (neutralCellCoulombInverse b z e) :=
    radial_form_inverse_selfAdjoint (cell_coulomb_form_positive b z).isSelfAdjoint e
  have hc : Continuous (fun x : ℝ => x/(1+2*m*max x 0)) :=
    continuous_id.div (by fun_prop) fun x => (by positivity)
  unfold pairInverse neutralCellCoulombHeat
  rw [←cfc_comp' _ _ _ (heat_diff t).continuous.continuousOn hc.continuousOn h,
    ←cfc_const_mul _ _ _ (heat_diff t).continuous.continuousOn]
  apply cfc_congr
  intro x _
  dsimp only
  by_cases hx : 0 < x
  · rw [max_eq_left hx.le,inverseHeat_positive_energy (by positivity) ht,
      inverseHeat_positive_energy hx ht,←Real.exp_add]
    congr 1
    field_simp
    ring
  · have h0 := le_of_not_gt hx
    rw [max_eq_right h0,mul_zero,add_zero,div_one]
    simp [inverseHeat,expNegInvGlue,div_nonpos_of_nonpos_of_nonneg h0 ht.le]

/-- The block coordinates of the zero-hop Hamiltonian and the Wilson
form. The lifting map P extracts the photon-vacuum one-pair channel at
relative position z, multiplied by a fixed positive square-integrable
envelope λ. Its reciprocal cancels when integrating the lifted kernel.
Only the vacuum column of the interaction enters. The two occurrences
of U express the form in energy coordinates. -/
structure NeutralChart (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : CellBasis) (m κ : ℝ) where
  U : ℝ → EndC H
  B : ℝ → EndC H
  vacuum : H
  pair : H
  column : ℝ → H
  projection : H →L[ℂ] Lp RadialL2 2 (volume : Measure Spatial)
  envelope : Spatial → ℝ
  positive : ∀ z, 0 < envelope z
  unit : ‖vacuum‖ = 1
  orth : ⟪pair,vacuum⟫ = 0
  symmetricU : ∀ e,IsSelfAdjoint (U e)
  symmetricB : ∀ e,IsSelfAdjoint (B e)
  ground : ∀ e, U e vacuum = neutralFrequency⁻¹ • vacuum
  pair_wave : ∀ᵐ z, projection pair z = envelope z • neutralPreparedMode
  resolvent : ∀ e v, ∀ᵐ z, projection ((U e * U e) v) z =
    pairInverse b z m e (projection v z)
  channel : Submodule ℂ H
  closed : IsClosed (channel : Set H)
  constant : pair ∈ channel
  invariant : ∀ e, ∀ v ∈ channel, (U e * U e) v ∈ channel
  creation : ∀ e, ∀ v ∈ channel, ⟪v,column e⟫ = ∫ z,
    ⟪(envelope z)⁻¹ • projection v z, neutralEndpointColumn b κ e z⟫
  form : ∀ e x, ⟪x,B e vacuum⟫ = neutralFrequency⁻¹ • ⟪U e x,column e⟫

namespace NeutralChart
variable {b : CellBasis} {m κ : ℝ} (A : NeutralChart H b m κ)

/-- Squaring the free vacuum inverse half-power gives the full inverse energy. -/
theorem eigen (e : ℝ) :
    (A.U e*A.U e) A.vacuum = (neutralFrequency^2)⁻¹ • A.vacuum := by
  rw [ContinuousLinearMap.mul_apply,A.ground,show A.U e (neutralFrequency⁻¹ • A.vacuum) =
    neutralFrequency⁻¹ • A.U e A.vacuum from ((A.U e).restrictScalars ℝ).map_smul _ _,
    A.ground,smul_smul,←sq,inv_pow]

theorem hopping (e : ℝ) :
    A.B e (A.U e A.vacuum) = (neutralFrequency^2)⁻¹ • A.U e (A.column e) := by
  have h : A.B e A.vacuum = neutralFrequency⁻¹ • A.U e (A.column e) := by
    apply ext_inner_left ℂ
    intro x
    rw [A.form,RCLike.real_smul_eq_coe_smul (K:=ℂ) _ (A.U e (A.column e)),inner_smul_real_right]
    exact congrArg (neutralFrequency⁻¹ • ·) ((A.symmetricU e).isSymmetric x (A.column e))
  rw [A.ground,show A.B e (neutralFrequency⁻¹ • A.vacuum) =
    neutralFrequency⁻¹ • A.B e A.vacuum from ((A.B e).restrictScalars ℝ).map_smul _ _,
    h,smul_smul,←sq,inv_pow]



end NeutralChart
end UV.OpticalPairVolume
