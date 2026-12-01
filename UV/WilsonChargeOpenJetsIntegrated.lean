import UV.WilsonChargeOpenJetsBudget
import UV.WilsonChargeOpenProbes

/-! Joint integration of open Fourier-spin paths and shared photon observables. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal

private abbrev I := FourierSpinSlot
private abbrev b := modeBasis I
private abbrev H (y : PreparedSample) (j : Fin 4) := (y.1.2 j : ℝ)
private abbrev μ (d : ℝ) (η : Measure (Fin 4→HopLength)) (ν : Measure PhotonSample) :=
  ((normalizedReturn d).prod η).prod ν

private instance countable_slots {J : Type*} [Countable J] (n : ℕ) : Countable (OpenSlots J n) := by
  induction n with
  | zero => exact (inferInstance : Countable PUnit)
  | succ n ih => exact (inferInstance : Countable (J×OpenSlots J n))

/-- A measurable scalar readout of the physical open line, using the actual
finite Fourier operators on every sample before passing to their limit. -/
def sampledOpenPair (m w e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ)
    (y : PreparedSample) (u v : ChargedSpace) : ℂ :=
  limUnder atTop (fun s => cutOpenPair s m w 1 (H y) (preparedPhase e Z y) u v)

private theorem sampled_pair_limit {m w : ℝ} (hm : 0<m) (hw : 0≤w) (e : ℝ)
    {Z : IntervalSlot→PhotonSample→ℝ} (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (y : PreparedSample) (u v : ChargedSpace) : ∃ z : ℂ,Tendsto
    (fun n => cutOpenPair n m w 1 (H y) (preparedPhase e Z y) u v) atTop (𝓝 z) := by
  let F := preparedPhase e Z y
  have slice {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      (g : α×β→γ) (mg : Measurable g) (a : α) : Measurable (fun x => g (a,x)) :=
    mg.comp ((measurable_const (a:=a)).prodMk (measurable_id (α:=β)))
  have fwd (j : Fin 4) : Measurable (F j true) :=
    slice (fun p : PreparedSample×Torus => preparedPhase e Z p.1 j true p.2) (prepared_phase_measurable e Z hZ j true) y
  have unit (j : Fin 4) (x : Torus) : ‖F j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (j : Fin 4) (x : Torus) : F j false x=conj (F j true (x-wilsonAxisDisplacement j (H y j))) :=
    (phase_mark_zero_conj ..).symm
  obtain ⟨R,_,_,_,conv⟩ := measured_open_propagator hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ (H y)
    (fun j => (y.1.2 j).property.1) F fwd unit rev
  refine ⟨⟪u,(R*principalDivision hm hw) v⟫,?_⟩
  exact (tendsto_const_nhds (x:=u)).inner (𝕜:=ℂ) (conv v)

private theorem pair_measurable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (e : ℝ)
    {Z : IntervalSlot→PhotonSample→ℝ} (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (u v : ChargedSpace) : Measurable (fun y => sampledOpenPair m w e Z y u v) := by
  let s (n : Finset TorusMode) (y : PreparedSample) := cutOpenPair n m w 1 (H y) (preparedPhase e Z y) u v
  have hlen (j : Fin 4) : Measurable (fun y : PreparedSample => H y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have sm (n : Finset TorusMode) : Measurable (s n) :=
    cut_pair_measurable n m w 1 hlen (prepared_phase_measurable e Z hZ) u v
  have point (y : PreparedSample) : Tendsto (fun n => s n y) atTop (𝓝 (sampledOpenPair m w e Z y u v)) :=
    tendsto_nhds_limUnder (sampled_pair_limit hm hw e hZ y u v)
  exact measurable_of_tendsto_metrizable' atTop sm (tendsto_pi_nhds.mpr point)

section Sample
variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) {Z : IntervalSlot→PhotonSample→ℝ}
    (e : ℝ) (y : PreparedSample)
    (meas : ∀ j o,Measurable (preparedInterval Z y j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |preparedInterval Z y j o x|^n) 2 normalizedTorusVolume)

private theorem pair_true (u v : ChargedSpace) :
    let R := openRelativeInverse (m:=m) (w:=w) (H y) meas mom e
    sampledOpenPair m w e Z y u v=⟪u,(R*principalDivision hm hw) v⟫ := by
  intro R
  have rev (j x) : preparedInterval Z y j false x=
      -preparedInterval Z y j true (x-wilsonAxisDisplacement j (H y j)) := by simp [preparedInterval,preparedSlot]
  have conv := (ordered_open_propagator hm hw (H y) (fun j => (y.1.2 j).property.1) meas mom rev e).2.2.2 v
  apply Filter.Tendsto.limUnder_eq
  simpa only [cutOpenPair,funext (fun j => funext (fun o => funext (prepared_phase_readout e Z y j o)))] using
    (tendsto_const_nhds (x:=u)).inner (𝕜:=ℂ) conv

private theorem divided_basis (i : I) :
    principalDivision hm hw (b i)= ((wilsonPrincipal m w i.2:ℂ)⁻¹) • b i := by
  have basis : b i=lp.single (E:=fun _ : I => ℂ) 2 i (1:ℂ) :=
    (b.repr_symm_single i).symm
  ext j
  change (wilsonPrincipal m w j.2:ℂ)⁻¹*(b i j)=(wilsonPrincipal m w i.2:ℂ)⁻¹*(b i j)
  rw [basis]
  by_cases same : j=i
  · rw [same]
  · simp only [lp.single_apply_ne _ _ _ same,mul_zero]

include hm hw in
private theorem sampled_relative_entry (i j : I) :
    sampledOpenPair m w e Z y (b i) (b j)*(wilsonPrincipal m w j.2:ℂ)=
      openEntry (openRelativeInverse (m:=m) (w:=w) (H y) meas mom e) i j := by
  rw [pair_true hm hw e y meas mom,ContinuousLinearMap.mul_apply,divided_basis hm hw,map_smul,inner_smul_right]
  have pos : 0<wilsonPrincipal m w j.2 := by unfold wilsonPrincipal; positivity
  field_simp [Complex.ofReal_ne_zero.mpr pos.ne']
  rfl

end Sample

/-- Sampled matrix element of a signed inverse-dressed charged hop. All
intermediate Fourier-spin labels of the inverse and vertex are retained. -/
def sampledOpenHop (m w e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample)
    (j : ℕ) (i k : I) : ℂ :=
  -(∑' l : I,(sampledOpenPair m w e Z y (b i) (b l)*(wilsonPrincipal m w l.2:ℂ))*
    sampleSection id m w (H y) (fun t o x => phaseMark j e (preparedInterval Z y t o x)) l k)

private theorem sampled_hop_sum {m w : ℝ} (hm : 0<m) (hw : 0≤w) {Z : IntervalSlot→PhotonSample→ℝ}
    (e : ℝ) (y : PreparedSample)
    (meas : ∀ j o,Measurable (preparedInterval Z y j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |preparedInterval Z y j o x|^n) 2 normalizedTorusVolume)
    (j : ℕ) (i k : I) :
    let A := openHopMark (m:=m) (w:=w) (H y) meas mom
    let R := openRelativeInverse (m:=m) (w:=w) (H y) meas mom e
    HasSum (fun l : I => (sampledOpenPair m w e Z y (b i) (b l)*(wilsonPrincipal m w l.2:ℂ))*
      sampleSection id m w (H y) (fun t o x => phaseMark j e (preparedInterval Z y t o x)) l k)
      (openEntry (R*A j e) i k) := by
  intro A R
  have entry (T : ChargedSpace→L[ℂ]ChargedSpace) (l k : I) : openEntry T l k=T (b k) l :=
    (b.repr_apply_apply _ _).symm
  rw [entry]
  apply (open_entry_apply R (A j e (b k)) i).congr_fun
  intro l
  rw [sampled_relative_entry hm hw e y meas mom,←open_hop_matrix_entry (m:=m) (w:=w) (H y) meas mom]
  exact congrArg (_*·) ((b.repr_apply_apply _ l).symm)

section Law
variable {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t))

include hm hw hd hZ marg in
private theorem sampled_hop_meas (e : ℝ) (j : ℕ) (i k : I) :
    AEMeasurable (fun y => sampledOpenHop m w e Z y j i k) (μ d η ν) := by
  let L (l : I) (y : PreparedSample) := (sampledOpenPair m w e Z y (b i) (b l)*(wilsonPrincipal m w l.2:ℂ))*
    sampleSection id m w (H y) (fun t o x => phaseMark j e (preparedInterval Z y t o x)) l k
  have hlen (t : Fin 4) : Measurable (fun y : PreparedSample => H y t) :=
    measurable_subtype_coe.comp ((measurable_pi_apply t).comp measurable_fst.snd)
  have phase (t o) : Measurable (fun q : PreparedSample×Torus => phaseMark j e (preparedInterval Z q.1 t o q.2)) := by
    change Measurable (fun q : PreparedSample×Torus => (-Complex.I*(preparedInterval Z q.1 t o q.2:ℂ))^j *
      Complex.exp ((e:ℂ)*(-Complex.I*(preparedInterval Z q.1 t o q.2:ℂ))))
    have h := prepared_interval_measurable hZ t o
    exact (((measurable_const.mul (Complex.measurable_ofReal.comp h)).pow_const _).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
        (Complex.measurable_ofReal.comp h)))))
  have ml (l) : Measurable (L l) := ((pair_measurable hm hw e hZ (b i) (b l)).mul_const _).mul
    (sample_section_measurable id m w hlen phase l k)
  apply AEMeasurable.neg
  apply aemeasurable_of_tendsto_metrizable_ae (f:=fun (s : Finset I) y => ∑ l∈s,L l y) atTop
    (fun s => (Finset.measurable_sum s (fun l _ => ml l)).aemeasurable)
  filter_upwards [(prepared_spatial_moments hd η hZ marg).2] with y mom
  let meas (t o) : Measurable (preparedInterval Z y t o) :=
    (prepared_interval_measurable hZ t o).comp (measurable_const.prodMk measurable_id)
  exact (sampled_hop_sum hm hw e y meas mom j i k).summable.hasSum

/-- Measurable representative for an individual unrestricted Fourier-spin
path of the physical open charged propagator. -/
def sampledOpenWord (m w e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample)
    (v : ChargedSpace) (marks : List ℕ) (i : I) (q : OpenSlots I marks.length) :=
  openPathWeight (sampledOpenHop m w e Z y) (fun i => sampledOpenPair m w e Z y (b i) v) marks i q

include hm hw hd hZ marg in
private theorem sampled_word_meas (e : ℝ) (v : ChargedSpace) (marks : List ℕ) (i : I)
    (q : OpenSlots I marks.length) :
    AEMeasurable (fun y => sampledOpenWord m w e Z y v marks i q) (μ d η ν) := by
  induction marks generalizing i with
  | nil => exact (pair_measurable hm hw e hZ (b i) v).aemeasurable
  | cons j t ih => exact (sampled_hop_meas hm hw hd η hZ marg e j i q.1).mul (ih _ q.2)

private theorem sampled_word_true (e : ℝ) (y : PreparedSample)
    (meas : ∀ j o,Measurable (preparedInterval Z y j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |preparedInterval Z y j o x|^n) 2 normalizedTorusVolume)
    (v : ChargedSpace) (marks : List ℕ) (i : I) :
    let A := openHopMark (m:=m) (w:=w) (H y) meas mom
    let R := openRelativeInverse (m:=m) (w:=w) (H y) meas mom e
    let D := principalDivision hm hw
    sampledOpenWord m w e Z y v marks i=openPathWeight (fun j => openEntry (-R*A j e)) ((R*D) v) marks i := by
  intro A R D
  have hop : sampledOpenHop m w e Z y=(fun j => openEntry (-R*A j e)) := by
    funext j i k
    rw [sampledOpenHop,(sampled_hop_sum hm hw e y meas mom j i k).tsum_eq]
    simp only [neg_mul,openEntry,ContinuousLinearMap.neg_apply,inner_neg_right]
    rfl
  have src : (fun i => sampledOpenPair m w e Z y (b i) v)=((R*D) v : I→ℂ) := by
    funext i
    exact (pair_true hm hw e y meas mom (b i) v).trans (b.repr_apply_apply _ _).symm
  unfold sampledOpenWord
  rw [hop,src]

include hm hw hd hZ marg in
/-- Absolute joint summability/integrability of every individual open
Fourier-spin path after insertion of an arbitrary square-integrable photon
observable of the same sample. The path sum commutes with that average. -/
theorem prepared_integrated_open_word (e : ℝ) (v : ChargedSpace) (marks : List ℕ) (i : I)
    (f : PreparedSample→ℂ) (hf : MemLp f 2 (μ d η ν)) :
    let F := fun q y => f y*sampledOpenWord m w e Z y v marks i q
    (∑' q, ∫⁻ y, ‖F q y‖ₑ ∂μ d η ν)<⊤ ∧
      (∫ y,∑' q,F q y ∂μ d η ν)=∑' q,∫ y,F q y ∂μ d η ν := by
  intro F
  obtain ⟨B,bi,dom⟩ := prepared_open_path_domination hd hm hw η hZ marg v marks f hf
  have mf (q) : AEStronglyMeasurable (F q) (μ d η ν) :=
    hf.aestronglyMeasurable.mul (sampled_word_meas hm hw hd η hZ marg e v marks i q).aestronglyMeasurable
  have fin : (∑' q, ∫⁻ y, ‖F q y‖ₑ ∂μ d η ν)<⊤ := by
    rw [←lintegral_tsum (fun q => (mf q).aemeasurable.enorm)]
    apply (lintegral_mono_ae (g:=fun y => ‖B y‖ₑ) ?_).trans_lt bi.hasFiniteIntegral
    filter_upwards [dom] with y h
    obtain ⟨meas,mom,hy⟩ := h
    have trueWord := sampled_word_true hm hw e y meas mom v marks i
    let g := sampledOpenWord m w e Z y v marks i
    have sg : Summable (fun q => ‖g q‖) := by
      change Summable (fun q => ‖sampledOpenWord m w e Z y v marks i q‖)
      rw [trueWord]
      exact (physical_open_word_paths hm hw (H y) meas mom e v marks i).1
    have sd : Summable (fun q => ‖F q y‖) := by
      simpa only [F,norm_mul] using sg.mul_left ‖f y‖
    simp_rw [←ofReal_norm_eq_enorm]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun q => norm_nonneg _) sd]
    apply ENNReal.ofReal_le_ofReal
    simp only [F,norm_mul,tsum_mul_left,trueWord]
    exact (hy e i).trans (le_abs_self _)
  exact ⟨fin,integral_tsum mf fin.ne⟩

end Law

end UV.WilsonCharge
