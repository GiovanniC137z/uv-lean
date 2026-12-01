import UV.WilsonChargeWickProjectionAverage

/-! Exact joint moment of charged Fourier-hop jets on one Wilson geometry. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate

/-- Total phase from the incoming charged momenta and all zero-coupling
Wilson phase derivatives at the assigned marks. -/
def markedHopPhase {V : Type} [Fintype V] (p : ℕ) (axis : V→Fin 4)
    (l : V→TorusMode) (a : V→ℝ) : ℂ :=
  (∏ v,Complex.exp ((((l v (axis v):ℝ)*a v:ℝ):ℂ)*Complex.I))*(-Complex.I)^p

theorem sampleHop_phase_jet_product {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (owner : Fin p→V) (axis : V→Fin 4) (k l : V→TorusMode) (a : V→ℝ) (X : V→Torus→ℝ) :
    (∏ v,sampleHop (k v) (l v) (axis v) (a v) (fun x =>
      phaseMark (univ.filter (fun i => owner i=v)).card 0 (X v x))) =
      ∫ x,(markedHopPhase p axis l a*chargedProjection k l x)*((∏ i,X (owner i) (x (owner i)):ℝ):ℂ)
        ∂Measure.pi (fun _ : V => normalizedTorusVolume) := by
  classical
  let n := fun v => (univ.filter (fun i => owner i=v)).card
  have degree (x : V→Torus) :
      (∏ v,phaseMark (n v) 0 (X v (x v)))=(-Complex.I)^p*((∏ i,X (owner i) (x (owner i)):ℝ):ℂ) := by
    have pow0 (t : ℝ) (m : ℕ) : phaseMark m 0 t=(-Complex.I*(t:ℂ))^m := by
      change (-Complex.I*(t:ℂ))^m * Complex.exp ((0:ℂ)*_)=_
      simp only [zero_mul,Complex.exp_zero,mul_one]
    let f := fun v => -Complex.I*(X v (x v):ℂ)
    calc
      _ = ∏ v, ∏ _i ∈ univ.filter (fun i => owner i=v),f v := by simp only [pow0,n,f,prod_const]
      _ = ∏ i,f (owner i) := prod_fiberwise' univ owner f
      _ = _ := by simp only [f,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_prod]
  unfold sampleHop
  rw [prod_mul_distrib,←integral_fintype_prod_eq_prod,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [prod_mul_distrib]
  change _ * (_ * ∏ v,phaseMark (n v) 0 (X v (x v)))=_
  rw [degree]
  unfold markedHopPhase chargedProjection
  ring

/-- Each marked hop carries its incoming Fourier translation and its own
signed interval. Arbitrarily many marks can occupy a hop, including the
two ends of the same Wick pair. -/
theorem bounded_marked_hop_wick {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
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
  have H := marked_wick_charged_transfers hd g mg depth field hZ owner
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

theorem marked_hop_wick_expansion {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool) (k l : V→TorusMode) :
    let a := fun s v => if dir v then ((g s).2 (axis v):ℝ) else -((g s).2 (axis v):ℝ)
    let A := fun s => markedHopPhase p axis l (a s)
    let hop := fun s z v => sampleHop (k v) (l v) (axis v) (a s v) (fun x =>
      phaseMark (univ.filter (fun i => owner i=v)).card 0 (preparedInterval Z (g s,z) (axis v) (dir v) x))
    let row := fun P q s => A s*routedPairRows owner (axis ∘ owner) (dir ∘ owner) k l P q (g s)
    (∫ s,∫ z,∏ v,hop s z v ∂ν ∂μ)=((wilsonWickPartnerLists p).map
      (fun P => ∑' q,∫ s,row P q s ∂μ)).sum ∧
      ∀ P,(∑' q,∫⁻ s,‖row P q s‖ₑ ∂μ)<⊤ := by
  simpa only [one_mul] using bounded_marked_hop_wick hd g mg depth field hZ owner axis dir k l (fun _ => 1) measurable_const
    (fun _ => (norm_one (α:=ℂ)).le)

end UV.WilsonCharge
