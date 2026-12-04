import UV.CompletionWilsonPreparedMoments
import UV.WilsonChargeSpinWick
import Lean.Util.CollectAxioms

/-! Actual marked compact Wilson entries on one prepared duration law.

Starting from the literal nonlinear phase jets, these theorems perform
one joint Gaussian Wick expansion, retain the incoming charged inverse
and its spin/orientation choices, and derive every local Fourier
conservation equation. All positions in the Wick list remain labelled,
including repetitions and self-contractions. The only probabilistic
bound is derived from the inverse moments of the given common law.
-/

noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Matrix Finset Filter
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
open private UV.WilsonCharge.cap_power from UV.WilsonPhotonIntervalWick
open private UV.WilsonCharge.scalar_marginal UV.WilsonCharge.mapped_sum from UV.WilsonPhotonAveragedWick
open private UV.WilsonCharge.row_measurable UV.WilsonCharge.list_sum from UV.WilsonChargeWickProjectionAverage
open private UV.WilsonCharge.weight_measurable UV.WilsonCharge.weight_bound from UV.WilsonChargeSpinWick

set_option maxHeartbeats 700000 in
/-- Each positional Wick pairing has finite total absolute mass after
summing all its photon momenta and integrating the supplied common depth.
The endpoints may depend measurably on that same geometry. -/
theorem prepared_pairing_momenta {S J : Type*} [MeasurableSpace S] {μ : Measure S} (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    (axis : J→Fin 4) (dir : J→Bool) (x : J→S→Torus) (mx : ∀ i,Measurable (x i)) (P : List (J×J)) :
    let row := fun k s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k
    (∑' k,∫⁻ s,ENNReal.ofReal |row k s| ∂μ)<⊤ ∧
      Integrable (fun s => ∑' k,row k s) μ ∧ (∫ s,∑' k,row k s ∂μ)=∑' k,∫ s,row k s ∂μ := by
  intro row
  let slot := fun i s => preparedSlot (axis i) (dir i) (g s,x i s)
  have sm (i) : Measurable (slot i) := (prepared_slot_measurable _ _).comp (mg.prodMk (mx i))
  have rm (k) : Measurable (row k) := by
    apply Finset.measurable_prod
    intro i _
    let u := (P.get i).1
    let v := (P.get i).2
    have obs (j : J) : Measurable (fun s => photonMode (slot j s) (k i)) :=
      (photon_mode_measurable _).comp (sm j)
    change Measurable (fun s => (portSign (dir u)*portSign (dir v))*inner ℝ (photonMode (slot u s) (k i)) (photonMode (slot v s) (k i)))
    exact (Measurable.inner (𝕜:=ℝ) (obs u) (obs v)).const_mul (portSign (dir u)*portSign (dir v))
  have major := (show Integrable (fun s => ((g s).1:ℝ)^(-(P.length:ℝ)/2)) μ from by
    simpa only [neg_div] using inverse ((P.length:ℝ)/2) (by positivity)).const_mul
      ((8*312*(1+|wilsonAxisSum|))^P.length)
  have cap : Integrable (fun s => intervalVarianceCap (g s).1^P.length) μ := by
    simpa only [Function.comp_apply,UV.WilsonCharge.cap_power] using major
  have cp (s) : 0≤ intervalVarianceCap (g s).1^P.length := by unfold intervalVarianceCap; positivity
  have upper (s) := interval_pairing_absolute (g s) (fun i => (axis i,dir i,x i s)) P
  have finite : (∑' k,∫⁻ s,ENNReal.ofReal |row k s| ∂μ)<⊤ := by
    rw [←lintegral_tsum (μ:=μ) (f:=fun k s => ENNReal.ofReal |row k s|)
      (fun k => (ENNReal.measurable_ofReal.comp (rm k).abs).aemeasurable)]
    refine (lintegral_mono (fun s => ?_)).trans_lt ((hasFiniteIntegral_iff_ofReal
      (.of_forall cp)).mp cap.hasFiniteIntegral)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (upper s).1]
    exact ENNReal.ofReal_le_ofReal (upper s).2.1
  have path_m : AEStronglyMeasurable (fun s => ∑' k,row k s) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (u:=Filter.atTop)
      (f:=fun (T : Finset (Fin P.length→TorusMode)) s => ∑ k∈T,row k s)
    · exact fun T => (Finset.measurable_sum T fun k _ => rm k).aestronglyMeasurable
    · refine .of_forall fun s => ?_
      have hs : Summable (fun k => ‖row k s‖) := (upper s).1
      exact hs.of_norm.hasSum
  have path_i := cap.mono' path_m (Filter.Eventually.of_forall fun s =>
    (norm_tsum_le_tsum_norm (upper s).1).trans (upper s).2.1)
  refine ⟨finite,path_i,integral_tsum (fun k => (rm k).aestronglyMeasurable) ?_⟩
  simpa only [←ofReal_norm_eq_enorm,Real.norm_eq_abs] using finite.ne


/-- The full expectation of any finite product of signed Wilson interval
readouts equals the finite list of labelled Wick pairings. Each pairing
has an absolutely integrable independent photon momentum for every edge,
with a single shared depth even for repeated endpoints. -/
theorem prepared_joint_wick_expansion {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (x : Fin p→S→Torus) (mx : ∀ i,Measurable (x i)) :
    let X := fun (i : Fin p) (q : S×PhotonSample) => preparedInterval Z (g q.1,q.2) (axis i) (dir i) (x i q.1)
    let row := fun (P : List (Fin p×Fin p)) k s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k
    Integrable (fun q => ∏ i,X i q) (μ.prod ν) ∧
      (∫ q,∏ i,X i q ∂μ.prod ν)=((wilsonWickPartnerLists p).map (fun P => ∑' k,∫ s,row P k s ∂μ)).sum ∧
      ∀ P, (∑' k,∫⁻ s,ENNReal.ofReal |row P k s| ∂μ)<⊤ := by
  classical
  intro X row
  let t := fun i s => preparedSlot (axis i) (dir i) (g s,x i s)
  let c := fun i => if dir i then (1:ℝ) else -1
  have mt (i) : Measurable (t i) := (prepared_slot_measurable _ _).comp (mg.prodMk (mx i))
  have mX (i) : Measurable (X i) :=
    (hZ.comp (((mt i).comp measurable_fst).prodMk measurable_snd)).const_mul (c i)
  have mem (i) : MemLp (fun q => |X i q|) p (μ.prod ν) := by
    letI : Fact (1≤((p+1:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1≤p+1 by omega)⟩
    have h := prepared_line_moments hZ (UV.WilsonCharge.scalar_marginal field) (fun s => (g s).1) inverse
      (fun _ : Unit => t i) (fun _ => mt i) (fun _ _ => rfl) (fun _ => c i)
      (p:=((p+1:ℕ):ℝ≥0∞)) (by simp) 1
    have hh := h.mono_exponent (show (p:ℝ≥0∞)≤((p+1:ℕ):ℝ≥0∞) by exact_mod_cast Nat.le_succ p)
    simpa only [dotProduct,Fintype.sum_unique,pow_one] using hh
  let B := fun q => ∑ i,|X i q|
  have bi : MemLp B p (μ.prod ν) := memLp_finset_sum univ fun i _ => mem i
  have bp (q) : 0≤B q := sum_nonneg fun i _ => abs_nonneg _
  have hi : Integrable (fun q => ∏ i,X i q) (μ.prod ν) := by
    apply bi.integrable_norm_pow'.mono' (Finset.measurable_prod _ fun i _ => mX i).aestronglyMeasurable
    apply Eventually.of_forall
    intro q
    rw [Real.norm_eq_abs,Finset.abs_prod,Real.norm_eq_abs,abs_of_nonneg (bp q)]
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=univ)
      (f:=fun i => |X i q|) (g:=fun _ => B q) (fun _ _ => abs_nonneg _)
      (fun i _ => single_le_sum (f:=fun i => |X i q|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have H (P : List (Fin p×Fin p)) := prepared_pairing_momenta g mg inverse axis dir x mx P
  let pairs := wilsonWickPartnerLists p
  have per (s) : (∫ z,∏ i,X i (s,z) ∂ν)=∑ j : Fin pairs.length, ∑' k,row (pairs.get j) k s :=
    (signed_interval_wick field (g s) (fun i => (axis i,dir i,x i s))).2.trans (UV.WilsonCharge.mapped_sum pairs _)
  refine ⟨hi,?_,fun P => (H P).1⟩
  rw [integral_prod _ hi,UV.WilsonCharge.mapped_sum]
  calc
    _ = ∫ s,∑ j : Fin pairs.length,∑' k,row (pairs.get j) k s ∂μ := integral_congr_ae (.of_forall per)
    _ = ∑ j : Fin pairs.length,∫ s,∑' k,row (pairs.get j) k s ∂μ :=
      integral_finset_sum _ (fun j _ => (H (pairs.get j)).2.1)
    _ = _ := sum_congr rfl fun j _ => (H (pairs.get j)).2.2


theorem prepared_weighted_interval_wick {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (x : Fin p→S→Torus) (mx : ∀ i,Measurable (x i))
    (B : S→ℂ) (mb : Measurable B) {C : ℝ} (hb : ∀ s,‖B s‖≤C) :
    let X := fun (i : Fin p) (q : S×PhotonSample) => preparedInterval Z (g q.1,q.2) (axis i) (dir i) (x i q.1)
    let row := fun (P : List (Fin p×Fin p)) k s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k
    Integrable (fun q => B q.1*((∏ i,X i q:ℝ):ℂ)) (μ.prod ν) ∧
    (∫ q,B q.1*((∏ i,X i q:ℝ):ℂ) ∂μ.prod ν)=
      ((wilsonWickPartnerLists p).map (fun P => ∑' k,∫ s,B s*(row P k s:ℂ) ∂μ)).sum ∧
      ∀ P, (∑' k,∫⁻ s, ‖B s*(row P k s:ℂ)‖ₑ ∂μ)<⊤ := by
  intro X row
  let Q := wilsonWickPartnerLists p
  have H := prepared_joint_wick_expansion g mg inverse field hZ axis dir x mx
  have hi : Integrable (fun q => B q.1*((∏ i,X i q:ℝ):ℂ)) (μ.prod ν) :=
    H.1.ofReal.bdd_mul (mb.comp measurable_fst).aestronglyMeasurable ⟨C,fun z => hb z.1⟩
  have rm P k : Measurable (row P k) := UV.WilsonCharge.row_measurable g mg axis dir x mx P k
  have upper (P) : (∑' k,∫⁻ s, ‖B s*(row P k s:ℂ)‖ₑ ∂μ)<⊤ := by
    apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top) (H.2.2 P))
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro s
    change ‖B s*(row P k s:ℂ)‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal |row P k s|
    rw [←ofReal_norm_eq_enorm,norm_mul,Complex.norm_real,Real.norm_eq_abs,ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hb s)) _
  have path (P) : Integrable (fun s => B s*((∑' k,row P k s:ℝ):ℂ)) μ :=
    (prepared_pairing_momenta g mg inverse axis dir x mx P).2.1.ofReal.bdd_mul mb.aestronglyMeasurable ⟨C,hb⟩
  have per (s) : (∫ z,B s*((∏ i,X i (s,z):ℝ):ℂ) ∂ν)=∑ j : Fin Q.length, B s*((∑' k,row (Q.get j) k s:ℝ):ℂ) := by
    rw [integral_const_mul,integral_complex_ofReal,(signed_interval_wick field (g s) (fun i => (axis i,dir i,x i s))).2,
      UV.WilsonCharge.list_sum,Complex.ofReal_sum,mul_sum]
  refine ⟨hi,?_,upper⟩
  rw [integral_prod _ hi,UV.WilsonCharge.list_sum]
  calc
    _ = ∫ s,∑ j : Fin Q.length,B s*((∑' k,row (Q.get j) k s:ℝ):ℂ) ∂μ := integral_congr_ae (.of_forall per)
    _ = _ := by
      rw [integral_finset_sum _ (fun j _ => path (Q.get j))]
      apply sum_congr rfl; intro j _
      simp_rw [Complex.ofReal_tsum,←tsum_mul_left]
      exact integral_tsum (fun k => (mb.mul (Complex.measurable_ofReal.comp (rm _ k))).aestronglyMeasurable) (upper _).ne


/-- Fourier coefficient of the joint interval moment: each assigned mark
uses its owner's Haar position. The charged transfer at each vertex must
equal the signed incidence of the oriented, paired photon momenta. -/
theorem prepared_wick_charged_transfers {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool) (k l : V→TorusMode)
    (A : S→ℂ) (mA : Measurable A) {C : ℝ} (hA : ∀ s,‖A s‖≤C) :
    let M := Measure.pi (fun _ : V => normalizedTorusVolume)
    let X := fun i (u : (S×(V→Torus))×PhotonSample) =>
      preparedInterval Z (g u.1.1,u.2) (axis i) (dir i) (u.1.2 (owner i))
    let integrand := fun (u : (S×(V→Torus))×PhotonSample) => (A u.1.1*chargedProjection k l u.1.2)*((∏ i,X i u:ℝ):ℂ)
    let routed := fun P q s => routedPairRows owner axis dir k l P q (g s)
    Integrable integrand ((μ.prod M).prod ν) ∧
      (∫ u,integrand u ∂(μ.prod M).prod ν)=((wilsonWickPartnerLists p).map
        (fun P => ∑' q,∫ s,A s*routed P q s ∂μ)).sum ∧
      ∀ P,(∑' q,∫⁻ s,‖A s*routed P q s‖ₑ ∂μ)<⊤ := by
  classical
  intro M X integrand routed
  let pos := fun i (u : S×(V→Torus)) => u.2 (owner i)
  let geom := fun (u : S×(V→Torus)) => g u.1
  let B := fun (u : S×(V→Torus)) => A u.1*chargedProjection k l u.2
  let R := fun (P : List (Fin p×Fin p)) q (u : S×(V→Torus)) =>
    B u*(intervalPairRows (geom u) (fun i => (axis i,dir i,pos i u)) P q:ℂ)
  have cp : Continuous (chargedProjection k l) := by unfold chargedProjection; fun_prop
  have mx i : Measurable (pos i) := (measurable_pi_apply _).comp measurable_snd
  have mB : Measurable B := (mA.comp measurable_fst).mul (cp.measurable.comp measurable_snd)
  have bB (u) : ‖B u‖≤C := by
    simp only [B,norm_mul,chargedProjection,norm_prod,Complex.norm_conj,torusCharacter_point_norm,prod_const_one,mul_one]
    exact hA _
  have W := prepared_weighted_interval_wick geom (mg.comp measurable_fst)
    (fun a ha => (inverse a ha).comp_fst M) field hZ axis dir pos mx B mB bB
  have hi (P q) : Integrable (R P q) (μ.prod M) := by
    refine ⟨(mB.mul (Complex.measurable_ofReal.comp (UV.WilsonCharge.row_measurable geom (mg.comp measurable_fst) axis dir pos mx P q))).aestronglyMeasurable,?_⟩
    exact (ENNReal.le_tsum q).trans_lt (W.2.2 P)
  have per (P q s) : (∫ x,R P q (s,x) ∂M)=A s*routed P q s := by
    simp only [R,B,mul_assoc,integral_const_mul]
    exact congrArg (A s*·) (wick_pair_projection (g s) k l owner axis dir P q)
  refine ⟨W.1,W.2.1.trans ?_,?_⟩
  · apply congrArg List.sum
    apply List.map_congr_left
    intro P _
    apply tsum_congr; intro q
    change (∫ u,R P q u ∂μ.prod M)=_
    rw [integral_prod _ (hi P q)]
    exact integral_congr_ae (.of_forall (per P q))
  · intro P
    refine (ENNReal.tsum_le_tsum fun q => ?_).trans_lt (W.2.2 P)
    change _ ≤ ∫⁻ u,‖R P q u‖ₑ ∂μ.prod M
    rw [lintegral_prod _ (hi P q).1.enorm]
    apply lintegral_mono
    intro s
    change ‖A s*routed P q s‖ₑ ≤ _
    rw [←per P q s]
    exact enorm_integral_le_lintegral_enorm _


/-- Each marked hop carries its incoming Fourier translation and its own
signed interval. Arbitrarily many marks can occupy a hop, including the
two ends of the same Wick pair. -/
theorem prepared_bounded_hop_wick {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool) (k l : V→TorusMode)
    (W : S→ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s,‖W s‖≤C) :
    let a := fun s v => if dir v then ((g s).2 (axis v):ℝ) else -((g s).2 (axis v):ℝ)
    let A := fun s => W s*markedHopPhase p axis l (a s)
    let hop := fun s z v => sampleHop (k v) (l v) (axis v) (a s v) (fun x =>
      phaseMark (univ.filter (fun i => owner i=v)).card 0 (preparedInterval Z (g s,z) (axis v) (dir v) x))
    let row := fun P q s => A s*routedPairRows owner (axis ∘ owner) (dir ∘ owner) k l P q (g s)
    (∫ s,W s*(∫ z,∏ v,hop s z v ∂ν) ∂μ)=((wilsonWickPartnerLists p).map
      (fun P => ∑' q,∫ s,row P q s ∂μ)).sum ∧
      ∀ P,(∑' q,∫⁻ s,‖row P q s‖ₑ ∂μ)<⊤ := by
  classical
  intro a A hop row
  let M := Measure.pi (fun _ : V => normalizedTorusVolume)
  let X := fun i (s : S) z (x : V→Torus) => preparedInterval Z (g s,z) (axis (owner i)) (dir (owner i)) (x (owner i))
  let F := fun (u : (S×(V→Torus))×PhotonSample) => (A u.1.1*chargedProjection k l u.1.2)*((∏ i,X i u.1.1 u.2 u.1.2:ℝ):ℂ)
  have ma (v) : Measurable (fun s => a s v) := by
    dsimp [a]
    split <;> fun_prop
  have mA : Measurable A := by unfold A markedHopPhase; fun_prop (disch := exact mW)
  have normA s : ‖A s‖≤C := by
    simp only [A,markedHopPhase,norm_mul,norm_prod,norm_pow,norm_neg,Complex.norm_I,one_pow,mul_one,Complex.norm_exp_ofReal_mul_I,prod_const_one]
    exact cap s
  have H := prepared_wick_charged_transfers g mg inverse field hZ owner
    (axis ∘ owner) (dir ∘ owner) k l A mA normA
  refine ⟨Eq.trans ?_ H.2.1,H.2.2⟩
  change _ = ∫ u,F u ∂(μ.prod M).prod ν
  let e := (MeasurableEquiv.prodAssoc : (S×(V→Torus))×PhotonSample ≃ᵐ S×(V→Torus)×PhotonSample)
  have he : MeasurePreserving e ((μ.prod M).prod ν) (μ.prod (M.prod ν)) := measurePreserving_prodAssoc _ _ _
  have hf : Integrable (fun u => F (e.symm u)) (μ.prod (M.prod ν)) := he.symm.integrable_comp_of_integrable H.1
  rw [←he.symm.integral_comp' F,integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with s hs
  change W s*(∫ z,∏ v,hop s z v ∂ν)=∫ x, F (e.symm (s,x)) ∂M.prod ν
  rw [integral_prod_symm _ hs]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have src := sampleHop_phase_jet_product owner axis k l (a s) (fun v => preparedInterval Z (g s,z) (axis v) (dir v))
  rw [show (∏ v,hop s z v)=_ from src,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,A]
  change W s * ((_ * _) * _) = (((W s * _) * _) * _)
  ring_nf
  rfl


/-- For each resolution of the spinor indices, axes and orientations, retain
the actual product of charged Fourier hops. Its Wick partner expansion is
absolutely summable in all the associated photon modes. -/
theorem prepared_resolved_spin_wick {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (c : V→SpinHopChoice) :
    (∫ s,resolvedSpinWeight m w i k c (g s)*(∫ z,resolvedHopJet owner Z i k c (g s) z ∂ν) ∂μ) =
      ((wilsonWickPartnerLists p).map
        (fun P => ∑' q,∫ s,resolvedHopRow owner m w i k c P q (g s) ∂μ)).sum ∧
    ∀ P,(∑' q,∫⁻ s, ‖resolvedHopRow owner m w i k c P q (g s)‖ₑ ∂μ)<⊤ :=
  prepared_bounded_hop_wick g mg inverse field hZ owner (fun v => (c v).2.1) (fun v => (c v).2.2)
    (fun v => (i v).2) (fun v => (k v).2) _ (UV.WilsonCharge.weight_measurable mg m w i k c)
    (fun s => UV.WilsonCharge.weight_bound hm hw i k c (g s))

private theorem prepared_resolved_spin_integrability {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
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
    apply (UV.WilsonCharge.weight_measurable mg m w i k c).mul
    unfold markedHopPhase
    fun_prop (disch := exact ma _)
  have hA (s) : ‖A s‖≤∏ v,((1+w)/(2*m))*wilsonChargedFactor (i v).2 := by
    simp only [A,markedHopPhase,norm_mul,norm_prod,norm_pow,norm_neg,Complex.norm_I,one_pow,mul_one,
      Complex.norm_exp_ofReal_mul_I,prod_const_one]
    exact UV.WilsonCharge.weight_bound hm hw i k c (g s)
  have h := prepared_wick_charged_transfers g mg inverse field hZ owner (axis ∘ owner) (dir ∘ owner)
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
theorem prepared_physical_spin_wick {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] (g : S→WilsonGeometry) (mg : Measurable g)
    (inverse : ∀ a : ℝ, 0≤a → Integrable (fun s => ((g s).1:ℝ)^(-a)) μ)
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
  have I := fun c => prepared_resolved_spin_integrability g mg inverse field hZ owner hm hw i k c
  have H := fun c => prepared_resolved_spin_wick g mg inverse field hZ owner hm hw i k c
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

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared Wilson Wick audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonCharge.prepared_pairing_momenta,
    `UV.WilsonCharge.prepared_joint_wick_expansion,
    `UV.WilsonCharge.prepared_weighted_interval_wick,
    `UV.WilsonCharge.prepared_wick_charged_transfers,
    `UV.WilsonCharge.prepared_bounded_hop_wick,
    `UV.WilsonCharge.prepared_resolved_spin_wick,
    `UV.WilsonCharge.prepared_physical_spin_wick]
  for name in roots do
    unless env.contains name do throwError "Missing prepared Wilson Wick root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared Wilson Wick axiom {dependency}"
  Lean.logInfo m!"Prepared Wilson Wick roots passed: {roots.size}"
  Lean.logInfo m!"Prepared Wilson Wick namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared Wilson Wick transitive axioms: {state.axioms.toList}"
