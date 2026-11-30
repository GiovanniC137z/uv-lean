import UV.MarkedRootWord
import UV.HeatLinkPhotonSampling
import UV.ContinueWilsonHardPhoton

/-! Positive majorants for sewing transverse photons and marked charged
curvature words at one common midpoint displacement. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
namespace UV.MarkedRoot

def sewnPhoton (r : ℝ) (v w : UnitVector OSFourSpace) (k : OSFourSpace) :=
  wilsonTransverseEntry v w k * HeatLinkMarks.photon r k

/-- Uniform in both unit polarizations. The harmonic mode contributes zero. -/
theorem sewn_photon_budget (b : NormalReciprocalBasis) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0<r → r≤1 → ∀ v w (k : NormalReciprocalLattice b),
      (1+‖(k:OSFourSpace)‖)^m*|sewnPhoton r v w k| ≤ C/r^(m+6)*normalPacketWeight k := by
  obtain ⟨ρ,hρ,H⟩ := normal_lattice_mode_gap b
  refine ⟨exp 1*((m+6).factorial:ℝ)/ρ^2,by positivity,?_⟩
  intro r hr h1 v w k
  by_cases hk : k=0
  · subst k; simp [sewnPhoton,HeatLinkMarks.photon,normalPacketWeight]; positivity
  let x := ‖(k:OSFourSpace)‖
  have hx : 0≤x := norm_nonneg _
  have hρx : ρ≤x := H k hk
  have hx' : 0<x := hρ.trans_le hρx
  have hP := polynomial_exp_budget hx hr h1 (m+6)
  have hK : |sewnPhoton r v w k|≤exp (-(r*x))/ρ^2 := by
    unfold sewnPhoton HeatLinkMarks.photon
    rw [abs_mul,abs_of_nonneg (div_nonneg (exp_pos _).le (sq_nonneg _))]
    apply (mul_le_of_le_one_left (div_nonneg (exp_pos _).le (sq_nonneg _)) (wilson_transverse_entry_bound ..)).trans
    apply div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ?_) (sq_pos_of_pos hρ) (pow_le_pow_left₀ hρ.le hρx _)
    change -(2*r*x)≤ -(r*x); nlinarith [mul_nonneg hr.le hx]
  change (1+x)^m*_ ≤ _/r^(m+6)*((1+x)^6)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (by positivity) 6)]
  calc _ ≤ ((1+x)^m*(exp (-(r*x))/ρ^2))*(1+x)^6 :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity)
       _ = ((1+x)^(m+6)*exp (-(r*x)))/ρ^2 := by rw [pow_add]; ring
       _ ≤ _ := (div_le_div_of_nonneg_right hP (sq_nonneg _)).trans_eq (by ring)

private theorem sum_norm_le_product {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i,0≤x i) :
    1+∑ i,x i ≤ ∏ i,(1+x i) := by
  classical
  have aux (s : Finset ι) : 1+∑ i∈s,x i ≤ ∏ i∈s,(1+x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi]
      have h := mul_le_mul_of_nonneg_left ih (show 0≤1+x i by linarith [hx i])
      nlinarith only [h,mul_nonneg (hx i) (Finset.sum_nonneg (s := s) fun j _ => hx j)]
  exact aux _

/-- One number of propagating heat segments per loop. Fractions may lie
on a face of the simplex. Each transfer is on the original carrier. -/
structure RootRouting (I L : ℕ) (b : NormalReciprocalBasis) where
  segments : Fin L → ℕ
  linearMarks : Fin L → ℕ
  timePower : Fin L → ℕ
  holonomy : Fin L → OSFourSpace
  gap : ℝ
  gap_pos : 0<gap
  externalSize : ℝ
  external_nonneg : 0≤externalSize
  shift : (i : Fin L) → (Fin I → NormalReciprocalLattice b) → Fin (segments i+1) → OSFourSpace
  shift_le : ∀ i p j, ‖shift i p j‖≤externalSize+∑ d,‖(p d:OSFourSpace)‖
  shifted_gap : ∀ i p (k : NormalReciprocalLattice b) j, gap≤‖(k:OSFourSpace)+holonomy i+shift i p j‖
  incoming : Fin I → UnitVector OSFourSpace
  outgoing : Fin I → UnitVector OSFourSpace

variable {I L : ℕ} {b : NormalReciprocalBasis}
def RootRouting.transfer (R : RootRouting I L b) (p : Fin I → NormalReciprocalLattice b) :=
  R.externalSize+∑ d,‖(p d:OSFourSpace)‖
def RootRouting.degree (R : RootRouting I L b) := ∑ i,(R.linearMarks i+6)
def RootRouting.costPower (R : RootRouting I L b) := (∑ i,(R.linearMarks i+10))+(R.degree+6)*I

/-- Pointwise envelope for all independent charged modes, photon momenta,
proper times and time fractions of one routed graph. -/
theorem RootRouting.sewn_bound (R : RootRouting I L b) :
    ∃ C : ℝ, 0≤C ∧ ∀ (r : ℝ), 0<r → r≤1 →
    ∀ (p : Fin I → NormalReciprocalLattice b) (k : Fin L → NormalReciprocalLattice b) (t : Fin L → ℝ),
      (∀ i,0<t i) → ∀ w : (i : Fin L) → Fin (R.segments i+1) → ℝ,
      (∀ i j,0≤w i j) → (∀ i,∑ j,w i j=1) →
    (∏ d, |sewnPhoton r (R.incoming d) (R.outgoing d) (p d)|) *
      (∏ i,(1+R.transfer p+‖(k i:OSFourSpace)‖)^(R.linearMarks i)*wordHeat (R.timePower i) r (t i)
        (wordEnergy (w i) (R.shift i p) (R.holonomy i) (k i))) ≤
    C/r^R.costPower * (∏ d,normalPacketWeight (p d)) *
      (∏ i,normalPacketWeight (k i)*(t i^(R.timePower i)*exp (-(R.gap^2/2)*t i))) := by
  let u := R.linearMarks
  let m := R.degree
  let B := fun i => 8*exp 1*((u i+6).factorial:ℝ)*(3+‖R.holonomy i‖+2*R.externalSize)^(u i+6)
  obtain ⟨A,hA,HA⟩ := sewn_photon_budget b m
  have hB (i) : 0≤B i := by dsimp [B]; have := R.external_nonneg; positivity
  refine ⟨(∏ i,B i)*A^I,mul_nonneg (Finset.prod_nonneg fun i _ => hB i) (pow_nonneg hA _),?_⟩
  intro r hr h1 p k t ht w hw hw1
  let W := ∏ d,(1+‖(p d:OSFourSpace)‖)
  have W0 : 1+∑ d,‖(p d:OSFourSpace)‖≤W := sum_norm_le_product _ (fun _ => norm_nonneg _)
  have W1 : 1≤W := (by linarith only [Finset.sum_nonneg (s := Finset.univ) (fun d _ => norm_nonneg (p d:OSFourSpace)),W0])
  have hP : 0≤R.transfer p := add_nonneg R.external_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let H := fun i => normalPacketWeight (k i)*(t i^(R.timePower i)*exp (-(R.gap^2/2)*t i))
  have hH (i) : 0≤H i := by dsimp [H,normalPacketWeight]; have := ht i; positivity
  let loop := fun i => (1+R.transfer p+‖(k i:OSFourSpace)‖)^(u i)*wordHeat (R.timePower i) r (t i)
    (wordEnergy (w i) (R.shift i p) (R.holonomy i) (k i))
  have hh (i) : 0≤loop i := by dsimp [loop,wordHeat]; have := ht i; positivity
  have loopB (i) : loop i ≤ ((B i/r^(u i+10))*W^(u i+6))*H i := by
    have hb := charged_word_bound (u i) (R.timePower i) (w i) (hw i) (hw1 i) (R.shift i p) (R.holonomy i) (k i)
      hP (R.shift_le i p) R.gap_pos.le (R.shifted_gap i p (k i)) hr h1 (ht i)
    have sz : 1+‖R.holonomy i‖+2*R.transfer p ≤ (3+‖R.holonomy i‖+2*R.externalSize)*W := by
      unfold RootRouting.transfer
      nlinarith only [W0,W1,mul_nonneg (norm_nonneg (R.holonomy i)) (sub_nonneg.mpr W1),
        mul_nonneg R.external_nonneg (sub_nonneg.mpr W1)]
    rw [mul_assoc] at hb
    apply hb.trans (mul_le_mul_of_nonneg_right _ (hH i))
    dsimp only [B]
    have hb' := pow_le_pow_left₀ (by positivity) sz (u i+6)
    rw [mul_pow] at hb'
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by positivity : 0≤8*exp 1*((u i+6).factorial:ℝ))) (pow_nonneg hr.le _)).trans_eq
    ring
  have loop_prod := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hh i) (fun i _ => loopB i)
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] at loop_prod
  let ph := fun d => |sewnPhoton r (R.incoming d) (R.outgoing d) (p d)|
  have ph_prod := Finset.prod_le_prod (s := Finset.univ)
    (fun d _ => mul_nonneg (pow_nonneg (by positivity : 0≤1+‖(p d:OSFourSpace)‖) m) (abs_nonneg _))
    (fun d _ => HA r hr h1 (R.incoming d) (R.outgoing d) (p d))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,←pow_mul] at ph_prod
  change W^m*(∏ d,ph d) ≤ _ at ph_prod
  change (∏ i,loop i) ≤ (∏ i,B i)/r^(∑ i,(u i+10))*W^m*(∏ i,H i) at loop_prod
  change (∏ d,ph d)*(∏ i,loop i)≤_
  have hph : 0≤∏ d,ph d := Finset.prod_nonneg (fun d _ => abs_nonneg _)
  have h1' := mul_le_mul_of_nonneg_left loop_prod hph
  have hscale : 0≤(∏ i,B i)/r^(∑ i,(u i+10))*(∏ i,H i) := mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => hB i) (pow_nonneg hr.le _)) (Finset.prod_nonneg fun i _ => hH i)
  have h2' := mul_le_mul_of_nonneg_right ph_prod hscale
  apply h1'.trans
  calc _ = (W^m*(∏ d,ph d))*((∏ i,B i)/r^(∑ i,(u i+10))*(∏ i,H i)) := by ring
       _ ≤ _ := h2'.trans_eq (by unfold RootRouting.costPower; rw [pow_add]; dsimp only [H,m,u]; ring)

abbrev Samples (I L : ℕ) (b : NormalReciprocalBasis) (X : Type*) :=
  X × ((Fin I → NormalReciprocalLattice b) × (Fin L → NormalReciprocalLattice b × ℝ))

def graphLaw {X : Type*} [MeasurableSpace X] (I L : ℕ) (b : NormalReciprocalBasis) (μ : Measure X) :
    Measure (ℝ × Samples I L b X) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod (μ.prod ((Measure.pi fun _ : Fin I => (Measure.count : Measure (NormalReciprocalLattice b))).prod
    (Measure.pi fun _ : Fin L => (Measure.count : Measure (NormalReciprocalLattice b)).prod (volume.restrict (Ioi (0:ℝ))))))

def RootRouting.rawBudget (R : RootRouting I L b) (r : ℝ) (p : Fin I → NormalReciprocalLattice b)
    (z : Fin L → NormalReciprocalLattice b × ℝ) (w : (i : Fin L) → Fin (R.segments i+1) → ℝ) :=
  (∏ d,|sewnPhoton r (R.incoming d) (R.outgoing d) (p d)|) *
    ∏ i,(1+R.transfer p+‖((z i).1:OSFourSpace)‖)^(R.linearMarks i)*wordHeat (R.timePower i) r (z i).2
      (wordEnergy (w i) (R.shift i p) (R.holonomy i) (z i).1)

/-- A common vacuum density integrates the entire finite routed graph. All
charges, photon momenta and proper times are simultaneous integration
variables. Time fractions of different loops may have any joint law. -/
theorem RootRouting.graph_integrable {X : Type*} [MeasurableSpace X] (R : RootRouting I L b)
    (μ : Measure X) [IsProbabilityMeasure μ] (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ)
    (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    (W u : ℝ → ℝ) (hi : IntegrableOn (weighted W u R.costPower) (Ioc 0 1))
    {K₀ : ℝ} (h₀ : 0≤K₀) (F : ℝ × Samples I L b X → ℂ) (hm : Measurable F)
    (hb : ∀ r∈Ioc (0:ℝ) 1, ∀ s p z, (∀ i,0<(z i).2) → ‖F (r,s,p,z)‖ ≤
      (K₀*weighted W u 0 r) * R.rawBudget r p z (w s)) :
    Integrable F (graphLaw I L b μ) := by
  obtain ⟨C,hC,H⟩ := R.sewn_bound
  let f := fun k : NormalReciprocalLattice b => normalPacketWeight (k:OSFourSpace)
  let T (i : Fin L) := RelativeSoft.expMonomial (R.gap^2/2) (R.timePower i)
  let g := fun (i : Fin L) (z : NormalReciprocalLattice b × ℝ) => f z.1*T i z.2
  let ν := (Measure.count : Measure (NormalReciprocalLattice b)).prod (volume.restrict (Ioi (0:ℝ)))
  let σ := Measure.pi (fun _ : Fin I => (Measure.count : Measure (NormalReciprocalLattice b)))
  let τ := Measure.pi (fun _ : Fin L => ν)
  have hδ : 0<R.gap^2/2 := half_pos (sq_pos_of_pos R.gap_pos)
  have hf : Integrable f Measure.count := momentum_lattice_weight_count b
  have hg (i) : Integrable (g i) ν := hf.mul_prod (RelativeSoft.exp_monomial_integrable hδ (R.timePower i))
  let K := fun (z : (Fin I → NormalReciprocalLattice b) × (Fin L → NormalReciprocalLattice b × ℝ)) =>
    (∏ d,f (z.1 d))*(∏ i,g i (z.2 i))
  have hK : Integrable K (σ.prod τ) := (Integrable.fintype_prod (fun _ : Fin I => hf)).mul_prod (Integrable.fintype_prod hg)
  have hK' : Integrable (fun s : Samples I L b X => K s.2) (μ.prod (σ.prod τ)) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod hK
  have hEnv := (hi.const_mul (K₀*C)).mul_prod hK'
  apply hEnv.mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ z ∂τ,∀ i,0<(z i).2 := by
    apply Filter.eventually_all.mpr
    intro i
    have hj : ∀ᵐ z ∂ν,0<z.2 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin L => ν) (i := i)).eventually hj
  have HT : ∀ᵐ z ∂graphLaw I L b μ,∀ i,0<(z.2.2.2 i).2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae ht))
  have HR : ∀ᵐ z ∂graphLaw I L b μ,z.1∈Ioc (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [HR,HT] with z hr ht
  obtain ⟨r,s,p,v⟩ := z
  have hp := H r hr.1 hr.2 p (fun i => (v i).1) (fun i => (v i).2) ht (w s) (hw s) (hw1 s)
  have hrw : 0≤weighted W u 0 r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have ew : weighted W u 0 r/r^R.costPower=weighted W u R.costPower r := by
    unfold weighted
    rw [zero_mul,sub_zero,exp_sub,mul_comm (R.costPower:ℝ),←rpow_def_of_pos hr.1,rpow_natCast];ring
  have h := (hb r hr s p v ht).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg h₀ hrw))
  apply h.trans_eq
  change (K₀*weighted W u 0 r)*(C/r^R.costPower*(∏ i,f (p i))*
      (∏ i,f (v i).1*((v i).2^(R.timePower i)*exp (-(R.gap^2/2)*(v i).2)))) = (K₀*C)*weighted W u R.costPower r*K (p,v)
  rw [←ew]
  have hT (i : Fin L) : T i (v i).2 = (v i).2^(R.timePower i)*exp (-(R.gap^2/2)*(v i).2) := by
    dsimp [T,RelativeSoft.expMonomial]; rw [neg_mul]
  dsimp only [K,g]; simp_rw [hT]; ring


end UV.MarkedRoot
