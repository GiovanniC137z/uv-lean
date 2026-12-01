import UV.WilsonPhotonPreparedPorts
import UV.WilsonChargeSpinWick

/-! Boundary quadratures and the charged Fourier projections of the marked
hops on the same sampled geometry and Gaussian field. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate

def projectedPorts {V : Type} {p b : ℕ} (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool)
    (t : Fin b→FourierBoundaryPort) (x : V→Torus) : Fin (p+b)→BoundaryIntervalPort :=
  Fin.append (fun i => .inl (axis (owner i),dir (owner i),x (owner i))) (fun i => .inr (t i))

def testedBoundaryWord {b : ℕ} (t : Fin b→FourierBoundaryPort)
    (g : WilsonGeometry) (z : PhotonSample×PhotonSample) :=
  ∏ i,boundaryReadout g.1 (modeEnergy (t i).1) (boundaryFourierTest (t i).1 (t i).2.1 (t i).2.2) z.1 z.2

def positionalBoundaryWick {V : Type} {p b : ℕ} (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool)
    (t : Fin b→FourierBoundaryPort) (g : WilsonGeometry) (x : V→Torus) : ℝ :=
  let P := projectedPorts owner axis dir t x
  ((wilsonWickPartnerLists (p+b)).map (CurvatureWick.matchingWeight (fun i j => jointPortCovariance g (P i) (P j)))).sum

/-- All fixed boundary modes are tested on the same two-copy sample as the
measured intervals. No independence of the boundary from a visited hop is used. -/
theorem prepared_boundary_hop_projection {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool) (k l : V→TorusMode)
    (t : Fin b→FourierBoundaryPort) (W : S→ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s,‖W s‖≤C) :
    let a := fun s v => if dir v then ((g s).2 (axis v):ℝ) else -((g s).2 (axis v):ℝ)
    let hop := fun s z v => sampleHop (k v) (l v) (axis v) (a s v) (fun x =>
      phaseMark (univ.filter (fun i => owner i=v)).card 0 (preparedInterval Z (g s,z) (axis v) (dir v) x))
    let M := Measure.pi (fun _ : V => normalizedTorusVolume)
    let U := fun s (z : PhotonSample×PhotonSample) => (W s*(testedBoundaryWord t (g s) z:ℂ))*(∏ v,hop s z.1 v)
    (∀ᵐ s ∂μ, Integrable (U s) (ν.prod ν)) ∧ Integrable (fun s => ∫ z,U s z ∂ν.prod ν) μ ∧
    (∫ s,∫ z,U s z ∂ν.prod ν ∂μ)=
      ∫ s,(W s*markedHopPhase p axis l (a s))*(∫ x,chargedProjection k l x*
        (positionalBoundaryWick owner axis dir t (g s) x:ℂ) ∂M) ∂μ := by
  classical
  intro a hop M U
  let Y := S×(V→Torus)
  let η := μ.prod M
  let photonLaw := ν.prod ν
  let G := fun (y : Y) => g y.1
  let tests : Fin (p+b)→PreparedPhotonPort Y := Fin.append
    (fun i => .interval (axis (owner i)) (dir (owner i)) (fun y => y.2 (owner i))
      ((measurable_pi_apply _).comp measurable_snd)) (fun i => .boundary (t i))
  have at_y y (i : Fin (p+b)) : (tests i).read y=projectedPorts owner axis dir t y.2 i := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simp only [tests,projectedPorts,Fin.append_left,PreparedPhotonPort.read]
    · simp only [tests,projectedPorts,Fin.append_right,PreparedPhotonPort.read]
  let B := fun y : Y => (W y.1*markedHopPhase p axis l (a y.1))*chargedProjection k l y.2
  have ma v : Measurable (fun s => a s v) := by dsimp [a]; split <;> fun_prop
  have mB : Measurable B := by
    have c : Continuous (chargedProjection k l) := by unfold chargedProjection; fun_prop
    apply Measurable.mul _ (c.measurable.comp measurable_snd)
    apply (mW.comp measurable_fst).mul
    unfold markedHopPhase
    fun_prop (disch := exact (ma _).comp measurable_fst)
  have bd (y : Y) : ‖B y‖≤C := by
    simp only [B,markedHopPhase,chargedProjection,norm_mul,norm_prod,norm_pow,norm_neg,Complex.norm_I,one_pow,
      mul_one,Complex.norm_exp_ofReal_mul_I,torusCharacter_point_norm,Complex.norm_conj,prod_const_one]
    exact cap _
  have main := prepared_joint_port_wick hd G (mg.comp measurable_fst)
    (depth.comp (measurePreserving_fst (μ:=μ) (ν:=M))) field hZ tests B mB bd
  let F := fun y : Y×(PhotonSample×PhotonSample) =>
    B y.1*((∏ i,jointPortReadout Z (G y.1) y.2 ((tests i).read y.1):ℝ):ℂ)
  have joint := main.1
  change Integrable F (η.prod photonLaw) at joint
  have project (s z) : (W s*(testedBoundaryWord t (g s) z:ℂ))*(∏ v,hop s z.1 v)=
      ∫ x,F ((s,x),z) ∂M := by
    have src := sampleHop_phase_jet_product owner axis k l (a s) (fun v => preparedInterval Z (g s,z.1) (axis v) (dir v))
    rw [show (∏ v,hop s z.1 v)=_ from src,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change _=B (s,x)*(((∏ i,jointPortReadout Z (G (s,x)) z ((tests i).read (s,x))):ℝ):ℂ)
    simp only [B,G,Fin.prod_univ_add,tests,Fin.append_left,Fin.append_right,PreparedPhotonPort.read,
      jointPortReadout,testedBoundaryWord,Complex.ofReal_mul,Complex.ofReal_prod]
    ring
  let e := (MeasurableEquiv.prodAssoc : Y×(PhotonSample×PhotonSample) ≃ᵐ S×(V→Torus)×(PhotonSample×PhotonSample))
  have he : MeasurePreserving e (η.prod photonLaw) (μ.prod (M.prod photonLaw)) := measurePreserving_prodAssoc _ _ _
  have hf : Integrable (fun v => F (e.symm v)) (μ.prod (M.prod photonLaw)) := he.symm.integrable_comp_of_integrable joint
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hf.prod_right_ae] with s hs
    simpa only [U,funext (project s)] using hs.integral_prod_right
  · apply hf.integral_prod_left.congr
    filter_upwards [hf.prod_right_ae] with s hs
    rw [integral_prod_symm _ hs]
    exact integral_congr_ae (.of_forall (fun z => (project s z).symm))
  calc
    _ = ∫ y,F y ∂η.prod photonLaw := by
      rw [←he.symm.integral_comp' F,integral_prod _ hf]
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with s hs
      rw [integral_prod_symm _ hs]
      exact integral_congr_ae (.of_forall (project s))
    _ = _ := by
      let U := fun (y : Y) => B y*(positionalBoundaryWick owner axis dir t (g y.1) y.2:ℂ)
      have inner y : (∫ z,F (y,z) ∂photonLaw)=U y := by
        change (∫ z,B y*((∏ i,jointPortReadout Z (G y) z ((tests i).read y):ℝ):ℂ) ∂ν.prod ν)=_
        rw [integral_const_mul,integral_complex_ofReal,(boundary_interval_wick field (G y) fun i => (tests i).read y).2]
        simp only [U,positionalBoundaryWick,at_y,G]
      have hi : Integrable U η := joint.integral_prod_left.congr (.of_forall inner)
      rw [integral_prod _ joint,show (fun x => ∫ z,F (x,z) ∂photonLaw)=U from funext inner,integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards with s
      dsimp only [U,B]
      simp_rw [mul_assoc,integral_const_mul]

open private UV.WilsonCharge.weight_measurable UV.WilsonCharge.weight_bound from UV.WilsonChargeSpinWick

/-- Matrix-entry form of the common two-copy projection, at fixed charged
Fourier labels. The observable is the actual product of dressed derivatives
and fixed nonzero boundary modes. Every labelled mark occupies its own
interval at the Haar position of its assigned charged vertex. -/
theorem weighted_dressed_boundary_wick_projection {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (t : Fin b→FourierBoundaryPort)
    (W : S→ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s,‖W s‖≤C) :
    let D := fun s z => ∏ v,sampleDressedMark m w (fun j => ((g s).2 j:ℝ))
      (fun j b' x => preparedInterval Z (g s,z) j b' x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    let M := Measure.pi (fun _ : V => normalizedTorusVolume)
    (∫ s,∫ z : PhotonSample×PhotonSample,(W s*(testedBoundaryWord t (g s) z:ℂ))*D s z.1 ∂ν.prod ν ∂μ)=
      ∑ c : V→SpinHopChoice,∫ s,
        ((W s*resolvedSpinWeight m w i k c (g s))*markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2)
          (fun v => visitHopLength (fun j => ((g s).2 j:ℝ)) (c v)))*
          (∫ x,chargedProjection (fun v => (i v).2) (fun v => (k v).2) x*
            (positionalBoundaryWick owner (fun v => (c v).2.1) (fun v => (c v).2.2) t (g s) x:ℂ) ∂M) ∂μ := by
  classical
  intro D M
  let B := fun c s (z : PhotonSample×PhotonSample) => ((W s*resolvedSpinWeight m w i k c (g s))*(testedBoundaryWord t (g s) z:ℂ))*
    resolvedHopJet owner Z i k c (g s) z.1
  have H := fun (c : V→SpinHopChoice) => prepared_boundary_hop_projection hd g mg depth field hZ owner (fun v => (c v).2.1)
    (fun v => (c v).2.2) (fun v => (i v).2) (fun v => (k v).2) t (fun s => W s*resolvedSpinWeight m w i k c (g s))
    (mW.mul (UV.WilsonCharge.weight_measurable mg m w i k c)) (fun s => by
      rw [norm_mul]; exact mul_le_mul (cap s) (UV.WilsonCharge.weight_bound hm hw i k c (g s))
        (norm_nonneg _) ((norm_nonneg _).trans (cap s)))
  have pos v : (univ.filter (fun n => owner n=v)).card ≠ 0 := by
    obtain ⟨n,hn⟩ := surj v
    exact Nat.ne_of_gt (card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  have point s (z : PhotonSample×PhotonSample) : (W s*(testedBoundaryWord t (g s) z:ℂ))*D s z.1=∑ c,B c s z := by
    simp only [D,dressed_entry_spin_resolution hm hw _ _ (pos _),Fintype.prod_sum,prod_mul_distrib,
      B,resolvedSpinWeight,resolvedHopJet, mul_sum]
    apply sum_congr rfl; intro c _
    ring
  have hs : ∀ᵐ s ∂μ, ∀ c,Integrable (B c s) (ν.prod ν) := ae_all_iff.mpr (fun c => (H c).1)
  calc
    _ = ∫ s, ∑ c,∫ z,B c s z ∂ν.prod ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with s hi
      simp_rw [point s]
      exact integral_finset_sum _ (fun c _ => hi c)
    _ = ∑ c,∫ s,∫ z,B c s z ∂ν.prod ν ∂μ := integral_finset_sum _ (fun c _ => (H c).2.1)
    _ = _ := sum_congr rfl (fun c _ => (H c).2.2)

/-- The unweighted two-copy projection of the actual dressed entries. -/
theorem dressed_boundary_wick_projection {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (t : Fin b→FourierBoundaryPort) :
    let D := fun s z => ∏ v,sampleDressedMark m w (fun j => ((g s).2 j:ℝ))
      (fun j b' x => preparedInterval Z (g s,z) j b' x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    let M := Measure.pi (fun _ : V => normalizedTorusVolume)
    (∫ s,∫ z : PhotonSample×PhotonSample,(testedBoundaryWord t (g s) z:ℂ)*D s z.1 ∂ν.prod ν ∂μ)=
      ∑ c : V→SpinHopChoice,∫ s,
        (resolvedSpinWeight m w i k c (g s)*markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2)
          (fun v => visitHopLength (fun j => ((g s).2 j:ℝ)) (c v)))*
          (∫ x,chargedProjection (fun v => (i v).2) (fun v => (k v).2) x*
            (positionalBoundaryWick owner (fun v => (c v).2.1) (fun v => (c v).2.2) t (g s) x:ℂ) ∂M) ∂μ := by
  simpa only [one_mul] using weighted_dressed_boundary_wick_projection hd g mg depth field hZ
    owner surj hm hw i k t (fun _ => 1) measurable_const (fun _ => le_rfl)

/-- Odd total numbers of external and visited photon marks give zero,
including when multiple marks share one charged vertex. -/
theorem odd_dressed_boundary_moment {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (t : Fin b→FourierBoundaryPort) (parity : Odd (p+b)) :
    let D := fun s z => ∏ v,sampleDressedMark m w (fun j => ((g s).2 j:ℝ))
      (fun j b' x => preparedInterval Z (g s,z) j b' x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    (∫ s,∫ z : PhotonSample×PhotonSample,(testedBoundaryWord t (g s) z:ℂ)*D s z.1 ∂ν.prod ν ∂μ)=0 := by
  intro D
  have empty : wilsonWickPartnerLists (p+b)=[] := by
    apply List.length_eq_zero_iff.mp
    by_contra hn
    have h := (wilson_wick_uses_each_mark (p+b) ⟨0,Nat.pos_of_ne_zero hn⟩).2
    obtain ⟨r,hr⟩ := parity
    omega
  simpa only [positionalBoundaryWick,empty,List.map_nil,List.sum_nil,Complex.ofReal_zero,mul_zero,
    integral_zero,Finset.sum_const_zero] using dressed_boundary_wick_projection hd g mg depth field hZ owner surj hm hw i k t

end UV.WilsonCharge
