import UV.ExchangeDepthGauss
import UV.ExchangeDepthTwinPhoton

/-! Bound the full electric action by twice the sum of the two single-return costs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def gaussSingle (d : ℝ) (q : ReturnHistory T) (v : ℝ) :=
  coulombEnergy (fun _=>d) ((2*π/d)^3) (q.1.2.val v) (active q v)

theorem constant_charge {a b V : ℝ} (hd : 0<d) (hv : 0<V)
    (r : C(ℝ,ℝ)) (z : Spatial) (p : ∀ v∈Icc a b,0<r v) :
    IntegrableOn (fun v => coulombEnergy (fun _=>d) V (r v) z) (Ioc a b) := by
  have mf := (measurable_coulomb_energy (fun _=>d) V).comp
    (r.continuous.measurable.prodMk (show Measurable (fun _ : ℝ => z) from measurable_const))
  have i : IntegrableOn (fun v => (r v)⁻¹) (Ioc a b) :=
    (r.continuous.continuousOn.inv₀ (fun v hv => (p v hv).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  apply (i.const_mul (26/(V*d^3))).mono' mf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with v h
  have w := (coulomb_energy_bound (δ:=fun _ => d) hd (fun _=>le_rfl) hv (p _ (Ioc_subset_Icc_self h)) z).2
  exact (Real.norm_of_nonneg w.1).le.trans w.2

theorem activeSingle (hd : 0<d) (q : ReturnHistory T) (h : onSlab q) :
    Integrable (gaussSingle d q) (slab T) ∧
      (∫ v,gaussSingle d q v ∂slab T)=returnGauss d q := by
  let V := (2*π/d)^3
  let f := fun v => coulombEnergy (fun _=>d) V (q.1.2.val v) (firstLift q)
  have eqn : gaussSingle d q=(span q).indicator f := by
    ext v
    by_cases a : v∈span q
    · simp [gaussSingle,active,f,V,a]
    · simp [gaussSingle,active,a,coulombEnergy,coulombMode]
  have j : IntegrableOn f (span q) := by
    have pos (v : ℝ) (hv : v∈Icc q.1.1.1 q.1.1.2) :=
      q.1.2.property v ⟨h.1.le.trans hv.1,hv.2.trans h.2.2.le⟩
    exact constant_charge hd (show 0<V by unfold V; positivity) q.1.2.val (firstLift q) pos
  rw [eqn]
  exact ⟨span_int q h j,span_integral q h f⟩

def bothGauss (d : ℝ) (q : Twin T) :=
  gaussAction d ((2*π/d)^3) q.1.2 (pairStart q) (pairStep q)

theorem bothGauss_meas (d : ℝ) : Measurable (@bothGauss T d) := by
  apply meas_gaussAction d _ (p:=fun q : Twin T => q.1.2) (x:=pairStart) (z:=pairStep) measurable_fst.snd
  · intro i
    fin_cases i <;> simp [pairStart] <;> fun_prop
  · intro i
    fin_cases i
    · exact active_meas.comp ((left_meas.comp measurable_fst).prodMk measurable_snd)
    · exact active_meas.comp ((right_meas.comp measurable_fst).prodMk measurable_snd)

theorem bothGauss_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    bothGauss d q ≤ 2*(returnGauss d (left q)+returnGauss d (right q)) := by
  have hv : 0<(2*π/d)^3 := by positivity
  obtain ⟨i₀,a₀⟩ := activeSingle hd (left q) hq.1
  obtain ⟨i₁,a₁⟩ := activeSingle hd (right q) hq.2
  rw [←a₀,←a₁,←integral_add i₀ i₁,←integral_const_mul]
  unfold bothGauss gaussAction
  apply integral_mono_of_nonneg (.of_forall fun _ => gauss_nn hv _ _ _ _) ((i₀.add i₁).const_mul 2)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv'
  exact doubled_gauss hd (fun _=>le_rfl) hv (q.1.2.property _ (Ioc_subset_Icc_self hv'))
    (pairStart q v) (pairStep q v)

def twinCost (d : ℝ) (q : Twin T) := pairPhoton d q + bothGauss d q

theorem twinCost_meas (d : ℝ) : Measurable (@twinCost T d) :=
  (pairPhoton_meas d).add (bothGauss_meas d)

theorem twinCost_nn (hd : 0<d) (q : Twin T) : 0≤twinCost d q :=
  add_nonneg (maxwell_nn (by positivity) ..) (gaussAction_nn _ (by positivity) ..)

theorem twinCost_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    twinCost d q ≤ 2*(returnCost d (left q)+returnCost d (right q)) := by
  unfold twinCost returnCost
  linarith only [(pair_photon_bound hd q hq).2.2,bothGauss_bound hd q hq]

end UV.BandExchange
