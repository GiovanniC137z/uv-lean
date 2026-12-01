import UV.WilsonChargeMarkedSpinResolution
import UV.WilsonChargeWickProjectionLoops

/-! Joint photon Wick expansion for the physical Wilson free inverse and
spin insertions, with the same finite spin and orientation choices at
every marked charged hop. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
open private UV.WilsonCharge.spin_bound from UV.WilsonChargeWickProjectionLoops
open private UV.WilsonCharge.spin_parameter from UV.WilsonChargeMeasured

theorem visit_spin_measurable {S : Type*} [MeasurableSpace S] (m w : ℝ) {h : S→Fin 4→ℝ}
    (mh : ∀ j, Measurable fun s => h s j) (i k : FourierSpinSlot) (c : SpinHopChoice) :
    Measurable (fun s => visitSpinEntry m w (h s) i k c) := by
  let a := fun s => wilsonCosineMass m w i.2 (h s)
  let v := fun s => wilsonSineMomentum i.2 (h s)
  have ma : Measurable a := by unfold a wilsonCosineMass; fun_prop (disch := exact mh _)
  have mv (j : Fin 4) : Measurable (fun s => v s j) := by
    change Measurable (fun s => Real.sin ((i.2 j:ℝ)*h s j)/h s j)
    fun_prop (disch := exact mh _)
  have sn : Measurable (fun s => ‖v s‖^2) := by
    simp_rw [diracMomentum_norm_sq]
    fun_prop (disch := exact mv _)
  have slash : Measurable (fun s => diracSlash (v s) i.1 c.1) := by
    simp only [diracSlash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop (disch := exact mv _)
  change Measurable (fun s => freeDiracPropagator (a s) (v s) i.1 c.1 *
    wilsonVisitSpin c.2.1 (portSign c.2.2) (h s c.2.1) w c.1 k.1)
  apply Measurable.mul _ (UV.WilsonCharge.spin_parameter _ _ _ _ _ (mh _))
  simp only [freeDiracPropagator,freeDiracNumerator,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  fun_prop

/-- The free incoming line retains the inverse quartic Fourier weight.
The bound is uniform in all four sampled lengths and both directions. -/
theorem visit_spin_bound {m w : ℝ} (hm : 0<m) (hw : 0≤w) (g : WilsonGeometry)
    (i k : FourierSpinSlot) (c : SpinHopChoice) :
    ‖visitSpinEntry m w (fun j => (g.2 j:ℝ)) i k c‖ ≤
      ((1+w)/(2*m))*wilsonChargedFactor i.2 := by
  let h := fun j => (g.2 j:ℝ)
  have free := wilson_physical_free_bound hm hw i.2 h
  rw [wilson_free_exact_inverse hm hw] at free
  have freecap : ‖freeDiracPropagator (wilsonCosineMass m w i.2 h) (wilsonSineMomentum i.2 h)‖ ≤
      m⁻¹*wilsonChargedFactor i.2 := free.trans_eq (by
    unfold wilsonPrincipal wilsonChargedFactor; field_simp [show m+4*w≠0 by positivity])
  have spin := UV.WilsonCharge.spin_bound hw (g.2 c.2.1) c.2.1 c.2.2
  rw [visitSpinEntry,norm_mul]
  apply (mul_le_mul ((wilson_matrix_entry_le_opnorm _ _ _).trans freecap)
    ((wilson_matrix_entry_le_opnorm _ _ _).trans spin) (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hm.le) (wilson_charged_factor_range _).1.le)).trans_eq
  ring

def resolvedSpinWeight {V : Type} [Fintype V] (m w : ℝ) (i k : V→FourierSpinSlot)
    (c : V→SpinHopChoice) (g : WilsonGeometry) : ℂ :=
  ∏ v,visitSpinEntry m w (fun j => (g.2 j:ℝ)) (i v) (k v) (c v)

def resolvedHopJet {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} (owner : Fin p→V)
    (Z : IntervalSlot→PhotonSample→ℝ) (i k : V→FourierSpinSlot) (c : V→SpinHopChoice)
    (g : WilsonGeometry) (z : PhotonSample) : ℂ :=
  ∏ v,sampleHop (i v).2 (k v).2 (c v).2.1 (visitHopLength (fun j => (g.2 j:ℝ)) (c v))
    (fun x => phaseMark (univ.filter (fun j => owner j=v)).card 0
      (preparedInterval Z (g,z) (c v).2.1 (c v).2.2 x))

def resolvedHopRow {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} (owner : Fin p→V)
    (m w : ℝ) (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) (P : List (Fin p × Fin p))
    (q : Fin P.length→TorusMode) (g : WilsonGeometry) : ℂ :=
  (resolvedSpinWeight m w i k c g * markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2)
    (fun v => visitHopLength (fun j => (g.2 j:ℝ)) (c v))) *
    routedPairRows owner (fun j => (c (owner j)).2.1) (fun j => (c (owner j)).2.2)
      (fun v => (i v).2) (fun v => (k v).2) P q g

private theorem weight_measurable {S V : Type} [MeasurableSpace S] [Fintype V] {g : S→WilsonGeometry}
    (mg : Measurable g) (m w : ℝ) (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) :
    Measurable (fun s => resolvedSpinWeight m w i k c (g s)) :=
  Finset.measurable_prod _ fun v _ => visit_spin_measurable m w
    (fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp mg.snd)) (i v) (k v) (c v)

private theorem weight_bound {V : Type} [Fintype V] {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) (g : WilsonGeometry) :
    ‖resolvedSpinWeight m w i k c g‖ ≤ ∏ v,((1+w)/(2*m))*wilsonChargedFactor (i v).2 := by
  rw [resolvedSpinWeight,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun v _ => visit_spin_bound hm hw g _ _ _)

/-- For each resolution of the spinor indices, axes and orientations, retain
the actual product of charged Fourier hops. Its Wick partner expansion is
absolutely summable in all the associated photon modes. -/
theorem resolved_spin_hop_wick {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) :
    (∫ s,resolvedSpinWeight m w i k c (g s)*(∫ z,resolvedHopJet owner Z i k c (g s) z ∂ν) ∂μ) =
      ((wilsonWickPartnerLists p).map
        (fun P => ∑' q,∫ s,resolvedHopRow owner m w i k c P q (g s) ∂μ)).sum ∧
    ∀ P,(∑' q,∫⁻ s, ‖resolvedHopRow owner m w i k c P q (g s)‖ₑ ∂μ)<⊤ :=
  bounded_marked_hop_wick hd g mg depth field hZ owner (fun v => (c v).2.1) (fun v => (c v).2.2)
    (fun v => (i v).2) (fun v => (k v).2) _ (weight_measurable mg m w i k c)
    (fun s => weight_bound hm hw i k c (g s))

private theorem resolved_spin_integrability {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) :
    let Vc := fun s z => resolvedSpinWeight m w i k c (g s)*resolvedHopJet owner Z i k c (g s) z
    (∀ᵐ s ∂μ, Integrable (Vc s) ν) ∧ Integrable (fun s => ∫ z, Vc s z ∂ν) μ := by
  intro Vc
  let M := Measure.pi (fun _ : V => normalizedTorusVolume)
  let axis := fun v => (c v).2.1
  let dir := fun v => (c v).2.2
  let a := fun s v => visitHopLength (fun j => ((g s).2 j:ℝ)) (c v)
  let W := fun s => resolvedSpinWeight m w i k c (g s)
  let A := fun s => W s*markedHopPhase p axis (fun v => (k v).2) (a s)
  let X := fun n (s : S) z (x : V→Torus) => preparedInterval Z (g s,z) (axis (owner n)) (dir (owner n)) (x (owner n))
  let F := fun (v : (S×(V→Torus))×PhotonSample) =>
    (A v.1.1*chargedProjection (fun t => (i t).2) (fun t => (k t).2) v.1.2)*((∏ n,X n v.1.1 v.2 v.1.2:ℝ):ℂ)
  have ma (v) : Measurable (fun s => a s v) := by dsimp [a,visitHopLength]; split <;> fun_prop
  have mA : Measurable A := by
    apply (weight_measurable mg m w i k c).mul
    unfold markedHopPhase
    fun_prop (disch := exact ma _)
  have hA (s) : ‖A s‖≤∏ v,((1+w)/(2*m))*wilsonChargedFactor (i v).2 := by
    simp only [A,markedHopPhase,norm_mul,norm_prod,norm_pow,norm_neg,Complex.norm_I,one_pow,mul_one,
      Complex.norm_exp_ofReal_mul_I,prod_const_one]
    exact weight_bound hm hw i k c (g s)
  have h := marked_wick_charged_transfers hd g mg depth field hZ owner (axis ∘ owner) (dir ∘ owner)
    (fun t => (i t).2) (fun t => (k t).2) A mA hA
  let e := (MeasurableEquiv.prodAssoc : (S×(V→Torus))×PhotonSample ≃ᵐ S×(V→Torus)×PhotonSample)
  have he : MeasurePreserving e ((μ.prod M).prod ν) (μ.prod (M.prod ν)) := measurePreserving_prodAssoc _ _ _
  have hF : Integrable (fun u => F (e.symm u)) (μ.prod (M.prod ν)) := he.symm.integrable_comp_of_integrable h.1
  have proj (s z) : Vc s z=∫ x,F ((s,x),z) ∂M := by
    have hhop := sampleHop_phase_jet_product owner axis (fun t => (i t).2) (fun t => (k t).2) (a s)
      (fun v => preparedInterval Z (g s,z) (axis v) (dir v))
    change W s*resolvedHopJet owner Z i k c (g s) z=_
    rw [show resolvedHopJet owner Z i k c (g s) z=_ from hhop, ←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    change W s*((_*_)*_)=(((W s*_)*_)*_)
    ring
  constructor
  · filter_upwards [hF.prod_right_ae] with s hs
    simpa only [funext (proj s)] using hs.integral_prod_right
  · apply hF.integral_prod_left.congr
    filter_upwards [hF.prod_right_ae] with s hs
    rw [integral_prod_symm _ hs,funext (proj s)]
    rfl

/-- A product of actual positive-order dressed matrix entries, averaged
over the photon field and the common geometry. The finite spin resolution
and Wick list are exact and each photon-mode row is absolutely summable. -/
theorem physical_spin_wick_expansion {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) :
    let dressed := fun s z => ∏ v,sampleDressedMark m w (fun j => ((g s).2 j:ℝ))
      (fun j b x => preparedInterval Z (g s,z) j b x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    (∫ s,∫ z,dressed s z ∂ν ∂μ)=∑ c : V→SpinHopChoice, ((wilsonWickPartnerLists p).map
      (fun P => ∑' q,∫ s,resolvedHopRow owner m w i k c P q (g s) ∂μ)).sum ∧
    ∀ c P,(∑' q,∫⁻ s, ‖resolvedHopRow owner m w i k c P q (g s)‖ₑ ∂μ)<⊤ := by
  classical
  intro dressed
  let B := fun c s z => resolvedSpinWeight m w i k c (g s)*resolvedHopJet owner Z i k c (g s) z
  have eqn (s z) : dressed s z=∑ c,B c s z := by
    have pos (v : V) : (univ.filter (fun n => owner n=v)).card ≠ 0 := by
      obtain ⟨n,hn⟩ := surj v
      exact Nat.ne_of_gt (card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    simp only [dressed,dressed_entry_spin_resolution hm hw _ _ (pos _),Fintype.prod_sum,prod_mul_distrib,
      B,resolvedSpinWeight,resolvedHopJet]
  have I := fun c => resolved_spin_integrability hd g mg depth field hZ owner hm hw i k c
  have H := fun c => resolved_spin_hop_wick hd g mg depth field hZ owner hm hw i k c
  refine ⟨?_, fun c => (H c).2⟩
  have hs : ∀ᵐ s ∂μ, ∀ c,Integrable (B c s) ν := ae_all_iff.mpr (fun c => (I c).1)
  calc (∫ s,∫ z,dressed s z ∂ν ∂μ) = ∫ s,∑ c,∫ z,B c s z ∂ν ∂μ := by
         apply integral_congr_ae
         filter_upwards [hs] with s hi
         simp_rw [eqn s]
         exact integral_finset_sum _ (fun c _ => hi c)
       _ = ∑ c,∫ s,∫ z,B c s z ∂ν ∂μ := integral_finset_sum _ (fun c _ => (I c).2)
       _ = _ := by
         refine sum_congr rfl (fun c _ => ?_)
         simpa only [B,integral_const_mul] using (H c).1
end UV.WilsonCharge
