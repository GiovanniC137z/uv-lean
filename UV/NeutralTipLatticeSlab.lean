import UV.NeutralTipLatticePath
import UV.NeutralTipReciprocalCell
import UV.NeutralTipDuhamelColumn

/-! The operator-to-path implication for the full-lattice neutral-tip
proposition. The sole transfer premise is the fixed-time equality on
the prepared pair and the actual hopping column. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Real Set Filter UV.NeutralTipPair UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology ComplexInnerProductSpace
private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H→L[ℂ]H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

def cellTimedCost {T : ℝ} (b : CellBasis) (p : ℝ×NeutralHopSample T) : ℝ :=
  let A := reciprocalCell b
  let V := boxVolume b
  latticeHeatChord A V (timedHop p).1 (timedHop p).2 + latticeCostAfter A V p

/-- Identify the unnormalized and vacuum-normalized hopping derivatives with
a given path expression under its fixed-time transfer identity. This step only
requires integrability of the response at the physical charges. -/
theorem neutral_cell_hopping_derivative_of_transfer {T m a : ℝ} (ht : 0<T)
    (hm : 0<m) (ha : 0<a) (b : CellBasis)
    (K : Kernel ℝ (NeutralHopSample T)) [IsMarkovKernel K]
    (integrable : ∀ e : ℝ,Integrable (fun p => exp (-(e^2*cellTimedCost b p))) (slabTimeLaw m T ⊗ₘ K))
    (U B : ℝ→Op H) (sU : ∀ e,IsSelfAdjoint (U e)) (sB : ∀ e,IsSelfAdjoint (B e))
    (v pair : H) (w : ℝ→H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0)
    (eigen : ∀ e,(U e*U e) v=a • v) (hop : ∀ e,B e (U e v)=a • U e (w e))
    (transfer : ∀ (e s : ℝ),s∈Ioo 0 T →
      ⟪pair,cfc (inverseHeat (T-s)) (U e*U e) (w e)⟫ =
        ((exp (-(T-s)/a)*slabWeight m T s*(∫ x,exp (-(e^2*cellTimedCost b (s,x))) ∂(K s)):ℝ):ℂ)) :
    let μ := slabTimeLaw m T ⊗ₘ K
    let L := fun u : ℝ => ∫ p,exp (-(u*cellTimedCost b p)) ∂μ
    let V := fun (e g : ℝ) => cfc (inverseHeat T) (formResolvent (U e) (B e) g) v
    ∀ e, HasDerivAt (fun g => ⟪pair,V e g⟫) ((-(exp (-T/a)*slabMass m T*L (e^2)):ℝ):ℂ) 0 ∧
      HasDerivAt (fun g => ⟪pair,V e g⟫ / ⟪v,V e g⟫) ((-(slabMass m T*L (e^2)):ℝ):ℂ) 0 := by
  intro μ L V e
  letI := slab_time_probability hm ht
  have sa : IsSelfAdjoint (U e*U e) := by
    change star (U e*U e)=_
    simp only [star_mul,(sU e).star_eq]
  have integrated :
      ⟪pair,oneHopTransfer (U e*U e) T a (w e)⟫ =
        ((exp (-T/a)*slabMass m T*L (e^2):ℝ):ℂ) := by
    have time : (∫ s in (0:ℝ)..T, slabWeight m T s * ∫ p,exp (-(e^2*cellTimedCost b (s,p))) ∂(K s)) =
        slabMass m T*L (e^2) := by
      rw [slab_time_integral hm ht]
      exact congrArg (slabMass m T * ·) (Measure.integral_compProd (integrable e)).symm
    rw [mul_assoc,←time,one_hop_transfer_pairing ha _ sa,intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo,←integral_const_mul,←integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [transfer e s hs,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    let W := slabWeight m T s
    let F := ∫ p,exp (-(e^2*cellTimedCost b (s,p))) ∂K s
    calc
      _ = (exp (-s/a)*exp (-(T-s)/a))*(W*F) := by dsimp [W,F]; ring
      _ = _ := by rw [←exp_add,show -s/a+ -(T-s)/a = -T/a by ring]
  have first := form_slab_duhamel_column (sU e) (sB e) ht ha v (w e) (eigen e) (hop e)
  have un := ((innerSL ℂ pair).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 first
  have norm := normalized_slab_duhamel_column (sU e) (sB e) ht ha v pair (w e) unit orth (eigen e) (hop e)
  constructor
  · change HasDerivAt (fun g => ⟪pair,V e g⟫) ⟪pair,-oneHopTransfer (U e*U e) T a (w e)⟫ 0 at un
    rw [inner_neg_right,integrated,←Complex.ofReal_neg] at un
    simpa only [neg_mul] using un
  · dsimp only at norm
    rw [integrated,←Complex.ofReal_neg,←Complex.ofReal_div] at norm
    convert norm using 1
    have nz := (exp_pos (-T/a)).ne'
    field_simp

/-- Once the stated fixed-time one-pair readout of the form and the
vacuum action agree, both amplitudes have the manuscript's threshold.
The scalar coefficient comes from the same Hamiltonian on both sides. -/
theorem neutral_cell_hopping_threshold_of_transfer {T κ m a : ℝ} (ht : 0<T) (hk : 0<κ)
    (hm : 0<m) (ha : 0<a) (b : CellBasis)
    (K : Kernel ℝ (NeutralHopSample T)) [IsMarkovKernel K]
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (marked : ∀ s∈Ioc 0 T, (K s).map (fun x => timedHop (s,x)) =
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ))
    (radial : ∀ s∈Ioc 0 T, (K s).map Prod.fst = neutralRadialLaw ν)
    (U B : ℝ→Op H) (sU : ∀ e,IsSelfAdjoint (U e)) (sB : ∀ e,IsSelfAdjoint (B e))
    (v pair : H) (w : ℝ→H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0)
    (eigen : ∀ e,(U e*U e) v=a • v) (hop : ∀ e,B e (U e v)=a • U e (w e))
    (transfer : ∀ (e s : ℝ),s∈Ioo 0 T →
      ⟪pair,cfc (inverseHeat (T-s)) (U e*U e) (w e)⟫ =
        ((exp (-(T-s)/a)*slabWeight m T s*(∫ x,exp (-(e^2*cellTimedCost b (s,x))) ∂(K s)):ℝ):ℂ)) :
    let μ := slabTimeLaw m T ⊗ₘ K
    let L := fun u : ℝ => ∫ p,exp (-(u*cellTimedCost b p)) ∂μ
    let V := fun (e g : ℝ) => cfc (inverseHeat T) (formResolvent (U e) (B e) g) v
    (∀ e, HasDerivAt (fun g => ⟪pair,V e g⟫) ((-(exp (-T/a)*slabMass m T*L (e^2)):ℝ):ℂ) 0 ∧
      HasDerivAt (fun g => ⟪pair,V e g⟫ / ⟪v,V e g⟫) ((-(slabMass m T*L (e^2)):ℝ):ℂ) 0) ∧
    (∀ n : ℕ,n≤9 → iteratedDerivWithin n L (Ici 0) 0=(-1:ℝ)^n*∫ p,(cellTimedCost b p)^n ∂μ) ∧
    Tendsto (fun e : ℝ => (L (e^2)-chargeMomentPolynomial μ (cellTimedCost b) (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro μ L V
  have data := lattice_marked_charge_threshold ht hk hm (reciprocalCell b) (box_volume_pos b) K ν marked radial
  change (∀ e : ℝ,Integrable (fun p => exp (-(e^2*cellTimedCost b p))) μ) ∧ _ at data
  exact ⟨neutral_cell_hopping_derivative_of_transfer ht hm ha b K data.1 U B sU sB v pair w unit orth
    eigen hop transfer,data.2.1,data.2.2⟩

end UV.SeamResummed
