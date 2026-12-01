import UV.WilsonPhotonBoundaryWick
import UV.WilsonPhotonAveragedWick

/-! Joint positional Wick expansion for measured signed intervals and fixed
boundary quadratures under one preparation and the two correlated readouts. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal
open private UV.WilsonCharge.probe_moment from UV.WilsonPhotonBoundaryWord
open private UV.WilsonCharge.scalar_marginal from UV.WilsonPhotonAveragedWick

inductive PreparedPhotonPort (S : Type) [MeasurableSpace S] where
  | interval (j : Fin 4) (b : Bool) (x : S→Torus) (mx : Measurable x)
  | boundary (t : FourierBoundaryPort)

def PreparedPhotonPort.read {S : Type} [MeasurableSpace S] (p : PreparedPhotonPort S) (s : S) : BoundaryIntervalPort :=
  match p with
  | .interval j b x _ => .inl (j,b,x s)
  | .boundary t => .inr t

theorem joint_port_moments {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    (p : PreparedPhotonPort S) (n : ℕ) :
    let X := fun (y : S×PhotonSample×PhotonSample) => jointPortReadout Z (g y.1) y.2 (p.read y.1)
    Measurable X ∧ MemLp X (n:ℝ≥0∞) (μ.prod (ν.prod ν)) := by
  intro X
  cases p with
  | interval j b x mx =>
    let t := fun s => preparedSlot j b (g s,x s)
    let c := if b then (1:ℝ) else -1
    have mt : Measurable t := (prepared_slot_measurable _ _).comp (mg.prodMk mx)
    have meas : Measurable X :=
      (hZ.comp ((mt.comp measurable_fst).prodMk measurable_snd.fst)).const_mul c
    letI : Fact (1≤((n+1:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1≤n+1 by omega)⟩
    have h := shared_line_moments hd hZ (UV.WilsonCharge.scalar_marginal field) (fun s => (g s).1) depth
      (fun _ : Unit => t) (fun _ => mt) (fun _ _ => rfl) (fun _ => c)
      (p:=((n+1:ℕ):ℝ≥0∞)) (by simp) 1
    have pr := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ:=ν) (ν:=ν))
    have mem := (h.mono_exponent (show (n:ℝ≥0∞)≤((n+1:ℕ):ℝ≥0∞) by exact_mod_cast Nat.le_succ n)).comp_measurePreserving pr
    refine ⟨meas, mem.mono' meas.aestronglyMeasurable (.of_forall fun y => ?_)⟩
    simp only [Function.comp_apply,dotProduct,Fintype.sum_unique,pow_one,Real.norm_eq_abs]
    rfl
  | boundary t =>
    let v := boundaryFourierTest t.1 t.2.1 t.2.2
    let q := modeEnergy t.1
    have hp : 0<q := mode_energy_pos t.1.2
    obtain ⟨mr,mb⟩ := boundary_regression_measurable hp
    have mL : Measurable (fun y : S×PhotonSample×PhotonSample => (g y.1).1) := (measurable_fst.comp mg).comp measurable_fst
    have meas : Measurable X := ((mr.comp mL).mul ((measurable_pi_apply v).comp measurable_snd.fst)).add
      ((mb.comp mL).mul ((measurable_pi_apply v).comp measurable_snd.snd))
    have m := (UV.WilsonCharge.probe_moment field v n).norm
    have a := m.comp_measurePreserving ((measurePreserving_fst (μ:=ν) (ν:=ν)).comp (measurePreserving_snd (μ:=μ)))
    have b := m.comp_measurePreserving ((measurePreserving_snd (μ:=ν) (ν:=ν)).comp (measurePreserving_snd (μ:=μ)))
    refine ⟨meas, (a.add b).mono' meas.aestronglyMeasurable (.of_forall fun y => ?_)⟩
    obtain ⟨hr,lr,hb,lb,_⟩ := boundary_regression_law (g y.1).1 hp
    change |boundaryRegression _ q*_+boundaryComplement _ q*_| ≤ |y.2.1 v|+|y.2.2 v|
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hb]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) lr) (mul_le_of_le_one_left (abs_nonneg _) lb)

/-- The Haar positions of arbitrarily many labelled visits may be sampled
as part of the geometry. The bounded Fourier/spin test may use this entire
sample. The covariance in each pairing is evaluated before geometry mixing. -/
theorem prepared_joint_port_wick {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {n : ℕ} (ports : Fin n→PreparedPhotonPort S) (B : S→ℂ) (mB : Measurable B)
    {C : ℝ} (cap : ∀ s,‖B s‖≤C) :
    let X := fun (i : Fin n) (y : S×PhotonSample×PhotonSample) => jointPortReadout Z (g y.1) y.2 ((ports i).read y.1)
    let K := fun s i j => jointPortCovariance (g s) ((ports i).read s) ((ports j).read s)
    let F := fun y => B y.1*((∏ i,X i y:ℝ):ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ (∫ y,F y ∂μ.prod (ν.prod ν))=
      ∫ s,B s*(((wilsonWickPartnerLists n).map (CurvatureWick.matchingWeight (K s))).sum:ℝ) ∂μ := by
  intro X K F
  have H := fun i => joint_port_moments hd g mg depth field hZ (ports i) n
  let A := fun y => ∑ i,|X i y|
  have mem : MemLp A (n:ℝ≥0∞) (μ.prod (ν.prod ν)) := memLp_finset_sum univ fun i _ => (H i).2.norm
  have pos y : 0≤A y := sum_nonneg fun _ _ => abs_nonneg _
  have hi : Integrable (fun y => ∏ i,X i y) (μ.prod (ν.prod ν)) := by
    apply mem.integrable_norm_pow'.mono' (Finset.measurable_prod _ (fun i _ => (H i).1)).aestronglyMeasurable
    apply ae_of_all; intro y
    rw [Real.norm_eq_abs,abs_prod,Real.norm_eq_abs,abs_of_nonneg (pos y)]
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=univ)
      (f:=fun i => |X i y|) (g:=fun _ => A y) (fun _ _ => abs_nonneg _)
      (fun i _ => single_le_sum (f:=fun j => |X j y|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hF : Integrable F (μ.prod (ν.prod ν)) := hi.ofReal.bdd_mul (mB.comp measurable_fst).aestronglyMeasurable ⟨C,fun y => cap y.1⟩
  refine ⟨hF,?_⟩
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards with s
  change (∫ z,B s*((∏ i,X i (s,z):ℝ):ℂ) ∂ν.prod ν)=_
  rw [integral_const_mul,integral_complex_ofReal]
  exact congrArg (fun v : ℝ => B s*(v:ℂ)) (boundary_interval_wick field (g s) fun i => (ports i).read s).2

end UV.WilsonCharge
