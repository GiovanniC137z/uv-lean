import UV.NeutralPairResolution
import UV.NeutralFinishSlab
import UV.ContinueSeamClockLimit
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology

open private heat_diff from UV.NeutralTipSlabVariation
open private approx poly from UV.NeutralPairResolution

namespace NeutralChart
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : CellBasis} {m κ : ℝ} (A : NeutralChart H b m κ)

theorem square (e : ℝ) : IsSelfAdjoint (A.U e * A.U e) := by
  rw [IsSelfAdjoint,star_mul,(A.symmetricU e).star_eq]

theorem closed_channel (e t : ℝ) :
    cfc (inverseHeat t) (A.U e * A.U e) A.pair ∈ A.channel := by
  let R := A.U e * A.U e
  have h (p : Polynomial ℝ) (v : H) (hv : v ∈ A.channel) :
      Polynomial.aeval R p v ∈ A.channel := by
    induction p using Polynomial.induction_on generalizing v with
    | C a =>
      rw [Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
        RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      exact A.channel.smul_mem _ hv
    | add p q ih iq =>
      rw [map_add,ContinuousLinearMap.add_apply]
      exact A.channel.add_mem (ih _ hv) (iq _ hv)
    | monomial n a ih =>
      rw [pow_succ,←mul_assoc,map_mul,Polynomial.aeval_X,ContinuousLinearMap.mul_apply]
      exact ih _ (A.invariant e v hv)
  exact A.closed.mem_of_tendsto
    ((ContinuousLinearMap.apply ℂ H A.pair).continuous.continuousAt.tendsto.comp
      (approx (inverseHeat t) (heat_diff t).continuous R (A.square e)))
    (.of_forall fun _ => h _ _ A.constant)

theorem pair_column_heat (hm : 0<m) (e : ℝ) {t : ℝ} (ht : 0<t) :
    ⟪A.pair,cfc (inverseHeat t) (A.U e*A.U e) (A.column e)⟫ =
      (exp (-(2*m*t)):ℂ)*(∫ z : Spatial, ⟪neutralPreparedMode,
        neutralCellCoulombHeat b z e t (neutralEndpointColumn b κ e z)⟫) := by
  let R := A.U e*A.U e
  let Q := fun z => pairInverse b z m e
  have sh : IsSelfAdjoint (cfc (inverseHeat t) R) := cfc_predicate _ _
  have h := neutral_project_cfc A.projection R Q (A.resolvent e) (A.square e)
    (fun _ => cfc_predicate _ _) (inverseHeat t) (heat_diff t).continuous A.pair
  refine (sh.isSymmetric A.pair (A.column e)).symm.trans ?_
  change ⟪cfc (inverseHeat t) R A.pair,A.column e⟫ = _
  rw [A.creation e _ (A.closed_channel e t),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h,A.pair_wave] with z hz hpair
  have sz : IsSelfAdjoint (neutralCellCoulombHeat b z e t) := cfc_predicate _ _
  have hp := A.positive z
  erw [hz,hpair,show Q z = pairInverse b z m e from rfl,pair_heat b e hm ht,
    ContinuousLinearMap.smul_apply,show (neutralCellCoulombHeat b z e t)
      (A.envelope z • neutralPreparedMode) =
      A.envelope z • (neutralCellCoulombHeat b z e t neutralPreparedMode) from
      ((neutralCellCoulombHeat b z e t).restrictScalars ℝ).map_smul _ _,
    smul_comm (exp _), inv_smul_smul₀ hp.ne',RCLike.real_smul_eq_coe_smul (K:=ℂ),
    inner_smul_real_left,sz.isSymmetric]
  rfl

variable [Nontrivial H]

def slab (T e g : ℝ) :=
  cfc (inverseHeat T) (formResolvent (A.U e) (A.B e) g) A.vacuum

theorem physical_hopping {T : ℝ} (ht : 0<T) (hk : 0<κ) (hm : 0<m) :
    let μ := neutralContinuousHopLaw m κ ht
    let L := fun u : ℝ => ∫ p, exp (-(u*cellTimedCost b p)) ∂μ
    ∀ e, HasDerivAt (fun g => ⟪A.pair,A.slab T e g⟫)
      ((-(exp (-T*neutralFrequency^2)*slabMass m T*L (e^2)):ℝ):ℂ) 0 ∧
      HasDerivAt (fun g => ⟪A.pair,A.slab T e g⟫ / ⟪A.vacuum,A.slab T e g⟫)
        ((-(slabMass m T*L (e^2)):ℝ):ℂ) 0 := by
  have hp : 0 < neutralFrequency := pi_pos.trans neutral_first_regular_mode.1.1
  have ha : 0 < (neutralFrequency^2)⁻¹ := by positivity
  have h := neutral_continuous_hopping_derivative_of_transfer ht hk hm ha b A.U A.B
    A.symmetricU A.symmetricB A.vacuum A.pair A.column A.unit A.orth A.eigen A.hopping
  simp only [div_inv_eq_mul] at h
  apply h
  intro e s hs
  rw [A.pair_column_heat hm e (sub_pos.mpr hs.2),neutral_cell_hopped_slab ht hs hk b e]
  simp only [slabWeight,Complex.ofReal_mul,neg_mul]
  ring

/-- The actual matrix element and its vacuum ratio have the same
twentieth-order obstruction. The minus sign is the Duhamel convention. -/
theorem physical_neutral_threshold {T : ℝ} (ht : 0<T) (hk : 0<κ) (hm : 0<m) :
    let μ := neutralContinuousHopLaw m κ ht
    let X := @cellTimedCost T b
    let L := fun u : ℝ => ∫ p, exp (-(u * X p)) ∂μ
    let P := fun e : ℝ => slabMass m T * UV.NeutralTipCharge.chargeMomentPolynomial μ X (e^2)
    let c := exp (-T*neutralFrequency^2)
    let F := fun e => -(deriv (fun g => ⟪A.pair,A.slab T e g⟫) 0).re
    let G := fun e => -(deriv (fun g => ⟪A.pair,A.slab T e g⟫ / ⟪A.vacuum,A.slab T e g⟫) 0).re
    (∀ e, F e = c * (slabMass m T * L (e^2)) ∧ G e = slabMass m T * L (e^2)) ∧
    (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, X p^n ∂μ) ∧
    Tendsto (fun e => (F e-c*P e)/e^20) (𝓝[>] 0) atTop ∧
    Tendsto (fun e => (G e-P e)/e^20) (𝓝[>] 0) atTop := by
  intro μ X L P c F G
  have h (e) : F e = c * (slabMass m T * L (e^2)) ∧ G e = slabMass m T * L (e^2) := by
    obtain ⟨hf,hg⟩ := A.physical_hopping ht hk hm e
    simp only [F,G,hf.deriv,hg.deriv,Complex.ofReal_re,neg_neg,c,mul_assoc]
    exact ⟨rfl,rfl⟩
  obtain ⟨jet,grow⟩ := UV.SeamAngular.seam_neutral_charge_threshold ht hk hm b
  have hn : Tendsto (fun e => (G e-P e)/e^20) (𝓝[>] 0) atTop := by
    apply (grow.const_mul_atTop (slab_mass_pos hm ht)).congr
    intro e
    rw [(h e).2]
    dsimp only [P,μ,X,L]
    ring
  refine ⟨h,jet,?_,hn⟩
  apply (hn.const_mul_atTop (show 0<c from exp_pos _)).congr
  intro e
  rw [(h e).1,(h e).2]
  ring

end NeutralChart
end UV.OpticalPairVolume
