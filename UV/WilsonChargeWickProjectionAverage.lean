import UV.WilsonChargeWickProjection

/-! Charged Fourier tests and Gaussian integration of the actual Wilson
intervals on one geometry and normalized marked return. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate

private theorem list_sum {A : Type*} {R : Type*} [AddCommMonoid R] (l : List A) (f : A→R) :
    (l.map f).sum=∑ i : Fin l.length,f (l.get i) := by
  conv_lhs => rw [←List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem row_measurable {S J : Type*} [MeasurableSpace S] (g : S→WilsonGeometry) (mg : Measurable g)
    (axis : J→Fin 4) (dir : J→Bool) (x : J→S→Torus) (mx : ∀ i,Measurable (x i))
    (P : List (J×J)) (k : Fin P.length→TorusMode) :
    Measurable (fun s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k) := by
  let slot := fun i s => preparedSlot (axis i) (dir i) (g s,x i s)
  have sm (i) : Measurable (slot i) := (prepared_slot_measurable _ _).comp (mg.prodMk (mx i))
  apply Finset.measurable_prod
  intro i _
  let u := (P.get i).1
  let v := (P.get i).2
  have obs (j : J) : Measurable (fun s => photonMode (slot j s) (k i)) := (photon_mode_measurable _).comp (sm j)
  change Measurable (fun s => (portSign (dir u)*portSign (dir v))*inner ℝ (photonMode (slot u s) (k i)) (photonMode (slot v s) (k i)))
  exact (Measurable.inner (𝕜:=ℝ) (obs u) (obs v)).const_mul _

theorem weighted_interval_wick {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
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
  have H := marked_return_wick_expansion hd g mg depth field hZ axis dir x mx
  have hi : Integrable (fun q => B q.1*((∏ i,X i q:ℝ):ℂ)) (μ.prod ν) :=
    H.1.ofReal.bdd_mul (mb.comp measurable_fst).aestronglyMeasurable ⟨C,fun z => hb z.1⟩
  have rm P k : Measurable (row P k) := row_measurable g mg axis dir x mx P k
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
    (return_pairing_momenta hd g mg depth axis dir x mx P).2.1.ofReal.bdd_mul mb.aestronglyMeasurable ⟨C,hb⟩
  have per (s) : (∫ z,B s*((∏ i,X i (s,z):ℝ):ℂ) ∂ν)=∑ j : Fin Q.length, B s*((∑' k,row (Q.get j) k s:ℝ):ℂ) := by
    rw [integral_const_mul,integral_complex_ofReal,(signed_interval_wick field (g s) (fun i => (axis i,dir i,x i s))).2,
      list_sum,Complex.ofReal_sum,mul_sum]
  refine ⟨hi,?_,upper⟩
  rw [integral_prod _ hi,list_sum]
  calc
    _ = ∫ s,∑ j : Fin Q.length,B s*((∑' k,row (Q.get j) k s:ℝ):ℂ) ∂μ := integral_congr_ae (.of_forall per)
    _ = _ := by
      rw [integral_finset_sum _ (fun j _ => path (Q.get j))]
      apply sum_congr rfl; intro j _
      simp_rw [Complex.ofReal_tsum,←tsum_mul_left]
      exact integral_tsum (fun k => (mb.mul (Complex.measurable_ofReal.comp (rm _ k))).aestronglyMeasurable) (upper _).ne


/-- The signed Wick amplitude after imposing each charged vertex's momentum transfer. -/
def routedPairRows {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool) (k l : V→TorusMode)
    (P : List (Fin p×Fin p)) (q : Fin P.length→TorusMode) (g : WilsonGeometry) : ℂ :=
      ∑ ε : Fin P.length→Bool,
        if ∀ v,k v-l v=edgeFlow (fun i => owner (P.get i).1) (fun i => owner (P.get i).2)
          (fun i => wickSignedMode (ε i) (q i)) v then
          ∏ i,wickSignedAmplitude (ε i) (pairAmplitude g (axis (P.get i).1) (axis (P.get i).2)
            (dir (P.get i).1) (dir (P.get i).2) (q i)) else 0

/-- Fourier coefficient of the joint interval moment: each assigned mark
uses its owner's Haar position. The charged transfer at each vertex must
equal the signed incidence of the oriented, paired photon momenta. -/
theorem marked_wick_charged_transfers {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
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
  have W := weighted_interval_wick hd geom (mg.comp measurable_fst)
    (depth.comp (measurePreserving_fst (μ:=μ) (ν:=M))) field hZ axis dir pos mx B mB bB
  have hi (P q) : Integrable (R P q) (μ.prod M) := by
    refine ⟨(mB.mul (Complex.measurable_ofReal.comp (row_measurable geom (mg.comp measurable_fst) axis dir pos mx P q))).aestronglyMeasurable,?_⟩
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

end UV.WilsonCharge
