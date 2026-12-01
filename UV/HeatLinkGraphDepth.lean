import UV.HeatLinkGraphSampling
import UV.HeatLinkRadialTail

/-! One determinant-tilted depth for the full absolute routed momentum
sum, including its exponentially small common-lapse tail. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Filter Set UV.SectorPlane UV.HeatLinkGround UV.HeatLinkDeterminant
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

variable {Y : Type*} [MeasurableSpace Y]

private theorem inverse_param {m : ℝ} (hm : 0<m) {s : Y → ℝ} (hs : Measurable s) (q : OSFourSpace) :
    Measurable (fun y => propagator m (s y) q) := by
  let p := fun y => exp (-((s y)^2*‖q‖^2)) • q
  have hq : Measurable p := by dsimp [p]; fun_prop
  have hN : Continuous (freeDiracNumerator m) := by
    unfold freeDiracNumerator diracSlash
    apply Continuous.add _ continuous_const
    apply continuous_const.smul
    apply continuous_finset_sum
    intro j _
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const
  have he (y) : propagator m (s y) q = freeDiracPropagator m (p y) := by
    simpa only [propagator,p,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse hm (s y) (UV.HeatMaxwell.heatSectorCoordinates.symm q)).1
  simp_rw [he,freeDiracPropagator]
  exact (Complex.continuous_ofReal.measurable.comp ((hq.norm.pow_const 2).add_const (m^2))).inv.smul
    (hN.measurable.comp hq)

private theorem block_widths_param {n : ℕ} (v : Vertex n) {m : ℝ} (hm : 0<m) {s w : Y → ℝ} (hw : Measurable w) (hs : Measurable s)
    (hp : ∀ y, 0<s y) (k : OSFourSpace) : Measurable (fun y => v.blockAtWidths m (w y) (s y) k) := by
  have hinv := inverse_param hm hw (k+v.incoming)
  let t := fun u => k+chordShift v.incoming v.transfers u
  have ht : Measurable t := measurable_const.add (chordShift_measurable ..)
  let A := fun x : OSFourSpace => iteratedFDeriv ℝ (n+1) unitKinetic x (fun i => (v.directions i).val)
  have hA : Continuous A := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n+1) => OSFourSpace)
    DiracMatrix (fun i => (v.directions i).val)).continuous.comp (unitKinetic.smooth (n+1)).continuous_iteratedFDeriv'
  have hmc : Measurable (fun z : Y × (Fin (n+1) → ℝ) => mark (s z.1) v.directions (t z.2)) := by
    simp_rw [mark_scaled (hp _)]
    exact ((hs.comp measurable_fst).inv.mul ((hs.comp measurable_fst).pow_const _)).smul
      (hA.measurable.comp ((hs.comp measurable_fst).smul (ht.comp measurable_snd)))
  exact hinv.mul (hmc.stronglyMeasurable.integral_prod_right' (ν := twoBandPathFractions (n+1))).measurable

private theorem chain_widths_param {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i))
    {m : ℝ} (hm : 0<m) {s w : Y → ℝ} (hw : Measurable w) (hs : Measurable s) (hp : ∀ y, 0<s y) (k : OSFourSpace) :
    Measurable (fun y => chainAtWidths v m (w y) (s y) k) := by
  have aux (L : List (Fin l)) : Measurable (fun y => (L.map (fun j => (v j).blockAtWidths m (w y) (s y) k)).prod) := by
    induction L with
    | nil => exact measurable_const
    | cons j L ih => exact (block_widths_param (v j) hm hw hs hp k).mul ih
  simpa only [List.map_ofFn,Function.comp_def] using aux (List.ofFn fun i : Fin l => i)

theorem routed_term_widths_param {G b} (R : Routing G b) {m : ℝ} (hm : 0<m) {s w r : Y → ℝ} (hw : Measurable w)
    (hs : Measurable s) (hp : ∀ y, 0<s y) (hr : Measurable r) (z : G.Modes b) :
    Measurable (fun y => R.termAtWidths m (w y) (s y) (r y) z) := by
  let p := z.1
  have he (i) : Measurable (fun y => openEntryAtWidths (R.opens i p) (R.firstMode i p) (R.lastMode i p)
      (R.firstSpin i) (R.lastSpin i) m (w y) (s y)) :=
    (Matrix.entryLinearMap ℂ ℂ _ _).toContinuousLinearMap.continuous.measurable.comp
      ((chain_widths_param _ hm hw hs hp _).mul (inverse_param hm hw _))
  have hc (i) : Measurable (fun y => cycleAtWidths (R.anchor i p) (R.tails i p) m (w y) (s y) (z.2 i)) :=
    (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
      ((block_widths_param _ hm hw hs hp _).mul (chain_widths_param _ hm hw hs hp _))
  have hP (i : Fin G.photons) : Measurable (fun y => ((wilsonTransverseEntry (R.photonTests i).incoming
      (R.photonTests i).outgoing (p i)*photon (r y) (p i) : ℝ):ℂ)) := by
    unfold photon; fun_prop
  exact ((Finset.measurable_prod _ (fun i _ => hP i)).mul (Finset.measurable_prod _ (fun i _ => he i))).mul
    (Finset.measurable_prod _ (fun i _ => hc i))

theorem routed_term_param {G b} (R : Routing G b) {m : ℝ} (hm : 0<m) {s r : Y → ℝ}
    (hs : Measurable s) (hp : ∀ y, 0<s y) (hr : Measurable r) (z : G.Modes b) :
    Measurable (fun y => R.term m (s y) (r y) z) :=
  routed_term_widths_param R hm hs hs hp hr z

def graphMass {G b} (R : Routing G b) (m σ r : ℝ) := ∑' z, ‖R.term m σ r z‖

theorem graph_mass_param {G b} (R : Routing G b) {m : ℝ} (hm : 0<m) {s r : Y → ℝ}
    (hs : Measurable s) (hp : ∀ y, 0<s y) (hr : Measurable r) (hrp : ∀ y, 0<r y) :
    Measurable (fun y => graphMass R m (s y) (r y)) := by
  have hJ : Measurable (fun z : Y × G.Modes b => ‖R.term m (s z.1) (r z.1) z.2‖) :=
    measurable_from_prod_countable_left (fun z => (routed_term_param R hm hs hp hr z).norm)
  obtain ⟨_,_,h⟩ := routed_graph_absolute b hm G
  have hEq (y) : (∫ z : G.Modes b, ‖R.term m (s y) (r y) z‖ ∂count) = graphMass R m (s y) (r y) := by
    have hi : Integrable (R.term m (s y) (r y)) count := integrable_count_iff.mpr (h R _ _ (hp y) (hrp y)).1
    simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul,graphMass] using integral_countable' hi.norm
  simp_rw [←hEq]
  exact (hJ.stronglyMeasurable.integral_prod_right' (ν := count)).measurable

/-- In reference units the geometric lapse is r^α, so the width is
its positive square root. This estimate retains the actual lattice
sum, spin traces and contact averages inside the one radial integral. -/
theorem shared_depth_graph {G b} (R : Routing G b) {m α d q E : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (h : 2*α<d-1) {c : ℝ} (hc : 0<c) (hmargin : c<2*q/(d-1)) :
    let F := fun r => tiltedDensity b m α 0 u r * graphMass R m (sqrt (r^α)) r
    IntegrableOn F (Ioc 0 1) ∧ ∃ B : ℝ, 0≤B ∧ ∀ η : ℝ, 0<η → η≤1 →
        (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, F r) ≤ B*exp (-c*η^(-(d-1)/α)) := by
  intro F
  obtain ⟨C,hC,H⟩ := routed_graph_absolute b hm G
  let N : ℝ := 2*α*G.cycles+2*G.photons
  have hN : 0≤N := by dsimp [N]; positivity
  obtain ⟨B,hB,hi,ht⟩ := charged_lapse_tail b hm hα hd hq u g huc hz hp hu hg h hN hc hmargin
  have hF (r) (hr : r ∈ Ioc (0:ℝ) 1) : F r ≤ C*tiltedDensity b m α N u r := by
    let σ := sqrt (r^α)
    have hrp := rpow_pos_of_pos hr.1 α
    have hσ : 0<σ := sqrt_pos.mpr hrp
    have h1 : σ≤1 := (sqrt_le_one).mpr (rpow_le_one hr.1.le hr.2 hα.le)
    have H' := (H R σ r hσ hr.1).2
    rw [min_eq_left h1,min_eq_left hr.2] at H'
    have hs : σ^4=(r^α)^2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul]; simp [σ,hrp.le]
    have he : ((σ^4)⁻¹)^G.cycles*((r^2)⁻¹)^G.photons = exp (-N*log r) := by
      rw [hs,rpow_def_of_pos hr.1,←exp_nat_mul,←exp_neg,←exp_nat_mul,
        show r^2=exp (2*log r) by rw [two_mul,exp_add,exp_log hr.1,pow_two],
        ←exp_neg,←exp_nat_mul,←exp_add]
      congr 1; dsimp [N]; ring
    have htilt (j : ℝ) : 0≤tiltedDensity b m α j u r := mul_nonneg (sq_nonneg _) (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left H' (htilt 0)).trans
    calc
      _ ≤ tiltedDensity b m α 0 u r * ((C*1)*((σ^4)⁻¹)^G.cycles*((r^2)⁻¹)^G.photons) := by
        apply mul_le_mul_of_nonneg_left _ (htilt 0)
        gcongr
        exact pow_le_one₀ hσ.le h1
      _ = _ := by
        rw [mul_one,mul_assoc C,he]
        simp only [tiltedDensity,zero_mul,sub_zero]
        rw [exp_sub,neg_mul,exp_neg,div_eq_mul_inv]
        ring
  let pos := fun x : ℝ => if 0<x then x else 1
  have hpos : Measurable pos := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have hpos' (r) : 0<pos r := by dsimp only [pos]; split <;> positivity
  have hsum := graph_mass_param R hm (Real.continuous_sqrt.measurable.comp (hpos.pow_const α))
    (fun r => sqrt_pos.mpr (rpow_pos_of_pos (hpos' r) α)) hpos hpos'
  have hmQ : Measurable (powerLog b m α) := (radialVacuumLog_measurable b m 1).comp (measurable_id.pow_const α)
  have hfmeas : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)) := by
    apply ((((huc.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (Real.measurable_exp.comp hmQ).aestronglyMeasurable |>.mul hsum.aestronglyMeasurable).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [F,tiltedDensity,pos,hr.1]
  have hFpos (r) : 0≤F r := mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (tsum_nonneg fun _ => norm_nonneg _)
  have hI : IntegrableOn F (Ioc 0 1) := (hi.const_mul C).mono' hfmeas
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by rw [Real.norm_of_nonneg (hFpos r)]; exact hF r hr)
  refine ⟨hI,C*B,mul_nonneg hC hB.le,fun η hη hη₁ => ?_⟩
  let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_lt (measurable_id.pow_const α) measurable_const)
  have hI' := setIntegral_mono_on (hI.mono_set (inter_subset_left (t := {r:ℝ | r^α<η})))
    ((hi.mono_set inter_subset_left).const_mul C) hS (fun r hr => hF r hr.1)
  apply hI'.trans
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht η hη hη₁) hC

end UV.HeatLinkMarks
