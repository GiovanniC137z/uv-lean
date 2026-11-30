import UV.ThermalPairGraphContinuumLines

/-! The routed finite-loop bare graph at zero temperature. The two marked
charged lines retain their signed real carrier frequencies and their
three-dimensional heat profiles throughout the product integration. -/

noncomputable section
namespace UV.ThermalPair.Graph
open Real Set MeasureTheory UV.SectorPlane

private def shifted (b : ContinuumTransfer) (rev : Bool) (p : ContinuumTransfer) :=
  (if rev then -p else p)+b

private def center (b : ContinuumTransfer) (rev : Bool) := if rev then -b else b

private theorem shifted_freq (m : ℝ) (b : ContinuumTransfer) (rev : Bool) (p : ContinuumTransfer) :
    twoBandFrequencyBound m (shifted b rev p).1 =
      twoBandFrequencyBound m (p.1+(center b rev).1) := by
  cases rev
  · rfl
  · change twoBandFrequencyBound m (-p.1+b.1)=twoBandFrequencyBound m (p.1+-b.1)
    rw [show -p.1+b.1 = -(p.1+-b.1) by ring]
    simp only [twoBandFrequencyBound,neg_sq]

private theorem shifted_heat (u : ℝ) (b : ContinuumTransfer) (rev : Bool) (p : ContinuumTransfer) :
    continuumHeat u (shifted b rev p).2 = continuumHeat u (p.2+(center b rev).2) := by
  cases rev
  · rfl
  · change continuumHeat u (-p.2+b.2)=continuumHeat u (p.2+-b.2)
    rw [show -p.2+b.2 = -(p.2+-b.2) by abel]
    simp only [continuumHeat,norm_neg]

/-- A charged cycle with two specified lines and any finite number of
additional lines, with signed affine momentum routing. -/
def continuumWord {N : ℕ} (b : Fin (N+2) → ContinuumTransfer) (rev : Fin (N+2) → Bool)
    (u m : ℝ) (p : ContinuumTransfer) : ℂ :=
  continuumCharged u m (shifted (b 0) (rev 0) p) *
  continuumCharged u m (shifted (b 1) (rev 1) p) *
    ∏ j : Fin N, continuumCharged u m (shifted (b j.succ.succ) (rev j.succ.succ) p)

private theorem word_measurable {X : Type*} [MeasurableSpace X] {N : ℕ}
    (b : Fin (N+2) → X → ContinuumTransfer) (rev : Fin (N+2) → Bool) (u m : ℝ)
    {p : X → ContinuumTransfer} (hp : Measurable p) (hb : ∀ j, Measurable (b j)) :
    Measurable (fun x => continuumWord (fun j => b j x) rev u m (p x)) := by
  have h (j : Fin (N+2)) :
      Measurable (fun x => continuumCharged u m (shifted (b j x) (rev j) (p x))) := by
    apply (continuumCharged_measurable u m).comp
    cases hr : rev j
    · exact hp.add (hb j)
    · exact hp.neg.add (hb j)
  exact ((h 0).mul (h 1)).mul (Finset.measurable_prod _ (fun j _ => h j.succ.succ))

open scoped MeasureTheory

/-- The absolute integral of the entire cycle is bounded independently
of all real transfers. Only two propagator frequency envelopes and one
spatial Gaussian are required. -/
theorem continuum_cycle_absolute {N : ℕ} (b : Fin (N+2) → ContinuumTransfer) (rev : Fin (N+2) → Bool)
    {u m : ℝ} (hu : 0<u) (hm : 0<m) :
    Integrable (continuumWord b rev u m) ∧
      (∫ p, ‖continuumWord b rev u m p‖) ≤
        m⁻¹^N*((π/m)*(∫ k, continuumHeat u k)) := by
  let a := center (b 0) (rev 0)
  let c := center (b 1) (rev 1)
  let f (ω : ℝ) := twoBandFrequencyBound m (ω+a.1)*twoBandFrequencyBound m (ω+c.1)
  let h (p : Spatial) := continuumHeat u (p+a.2)
  have freq := twoBand_frequency_product hm a.1 c.1
  have hs : Integrable h :=
    (measurePreserving_add_right volume a.2).integrable_comp_of_integrable (continuumHeat_integrable hu)
  have heq : (∫ p,h p) = ∫ p, continuumHeat u p :=
    (measurePreserving_add_right volume a.2).integral_comp
      (Homeomorph.addRight a.2).measurableEmbedding (continuumHeat u)
  have maj : Integrable (fun p : ContinuumTransfer => m⁻¹^N*(f p.1*h p.2)) :=
    (freq.1.mul_prod hs).const_mul _
  have bound (p : ContinuumTransfer) :
      ‖continuumWord b rev u m p‖≤m⁻¹^N*(f p.1*h p.2) := by
    let L := fun j : Fin (N+2) => continuumCharged u m (shifted (b j) (rev j) p)
    have h₀ := (continuumCharged_bound hu.le hm (shifted (b 0) (rev 0) p)).1
    rw [shifted_heat,shifted_freq] at h₀
    have fp (x : ℝ) : 0≤twoBandFrequencyBound m x := by unfold twoBandFrequencyBound; positivity
    have h₁ := continuumCharged_bound hu.le hm (shifted (b 1) (rev 1) p)
    have first : ‖L 0‖≤h p.2*twoBandFrequencyBound m (p.1+a.1) := h₀
    have second : ‖L 1‖≤twoBandFrequencyBound m (p.1+c.1) := by
      apply h₁.1.trans
      rw [shifted_freq]
      exact mul_le_of_le_one_left (fp _) h₁.2.1
    have further (j : Fin N) : ‖L j.succ.succ‖≤m⁻¹ := by
      have hj := continuumCharged_bound hu.le hm (shifted (b j.succ.succ) (rev j.succ.succ) p)
      exact hj.1.trans ((mul_le_of_le_one_left (fp _) hj.2.1).trans hj.2.2)
    have tail : (∏ j : Fin N, ‖L j.succ.succ‖)≤m⁻¹^N := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ) (fun (j : Fin N) _ => norm_nonneg (L j.succ.succ)) (fun j _ => further j))
    have hn : 0≤h p.2*twoBandFrequencyBound m (p.1+a.1) := mul_nonneg (exp_pos _).le (fp _)
    have hp : 0≤(h p.2*twoBandFrequencyBound m (p.1+a.1))*twoBandFrequencyBound m (p.1+c.1) :=
      mul_nonneg hn (fp _)
    rw [continuumWord,norm_mul,norm_mul,norm_prod]
    apply (mul_le_mul (mul_le_mul first second (norm_nonneg _) hn)
      tail (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hp).trans_eq
    dsimp only [f]
    ring
  have hmeas : Measurable (continuumWord b rev u m) :=
    word_measurable (fun j _ => b j) rev u m measurable_id (fun _ => measurable_const)
  have hi := maj.mono' hmeas.aestronglyMeasurable (ae_of_all _ bound)
  refine ⟨hi,(integral_mono hi.norm maj bound).trans ?_⟩
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,heq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right freq.2
    (integral_nonneg (fun _ => (exp_pos _).le))) (pow_nonneg (inv_nonneg.mpr hm.le) _)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

private theorem route_measurable (G : MomentumNetwork V E) (T : Finset E)
    (b : V → ContinuumTransfer) (e : E) :
    Measurable (fun q : MomentumNetwork.Chords T → ContinuumTransfer => G.route T b q e) := by
  classical
  have ext (j : E) :
      Measurable (fun q : MomentumNetwork.Chords T → ContinuumTransfer => MomentumNetwork.extendChords T q j) := by
    by_cases hj : j∈T
    · simpa only [MomentumNetwork.extendChords,dif_pos hj] using
        (measurable_const (a := (0:ContinuumTransfer)))
    · simpa only [MomentumNetwork.extendChords,dif_neg hj] using measurable_pi_apply (⟨j,hj⟩ : MomentumNetwork.Chords T)
  have bd (S : Finset E) (v : V) : Measurable (fun q : MomentumNetwork.Chords T → ContinuumTransfer =>
      G.boundary S (MomentumNetwork.extendChords T q) v) := by
    have atVertex (j : E) (w : V) :
        Measurable (fun q : MomentumNetwork.Chords T → ContinuumTransfer =>
          Pi.single (M := fun _ : V => ContinuumTransfer) w (MomentumNetwork.extendChords T q j) v) := by
      by_cases he : v=w
      · subst w
        simpa only [Pi.single_eq_same] using ext j
      · simpa only [Pi.single_eq_of_ne he] using
          (measurable_const (a := (0 : ContinuumTransfer)))
    simp only [MomentumNetwork.boundary,Finset.sum_apply,Pi.sub_apply]
    exact S.measurable_fun_sum (fun j _ => (atVertex j (G.tail j)).sub (atVertex j (G.head j)))
  by_cases he : e∈T
  · simp only [MomentumNetwork.route,dif_pos he,MomentumNetwork.residual,Pi.sub_apply]
    exact Finset.measurable_fun_sum _ (fun v _ => measurable_const.sub (bd _ v))
  · simpa only [MomentumNetwork.route,dif_neg he] using measurable_pi_apply (⟨e,he⟩ : MomentumNetwork.Chords T)

private def continuumPhotonWord (G : MomentumNetwork V E) (T : Finset E)
    (b : V→ContinuumTransfer) (r : ℝ) (q : MomentumNetwork.Chords T→ContinuumTransfer) : ℂ :=
  ((∏ e : (↥T), continuumMagnetic r (G.route T b q e.val)) *
    (∏ j : MomentumNetwork.Chords T, continuumMagnetic r (q j)):ℝ)

set_option maxHeartbeats 350000 in
private theorem continuum_photon_word (G : MomentumNetwork V E) (T : Finset E)
    (b : V→ContinuumTransfer) {r : ℝ} (hr : 0<r) :
    Measurable (continuumPhotonWord G T b r) ∧ Integrable (continuumPhotonWord G T b r) ∧
      (∫ q, ‖continuumPhotonWord G T b r q‖) ≤
        (∫ q, continuumMagnetic r q)^Fintype.card (MomentumNetwork.Chords T) := by
  classical
  let Q := MomentumNetwork.Chords T → ContinuumTransfer
  let D (q : Q) := ∏ j, continuumMagnetic r (q j)
  let P (q : Q) := ∏ e : (↥T), continuumMagnetic r (G.route T b q e.val)
  let W : Q → ℂ := continuumPhotonWord G T b r
  have hmP : Measurable P := Finset.measurable_prod _ (fun e _ =>
    (continuumMagnetic_measurable r).comp (route_measurable G T b e.val))
  have hmD : Measurable D := Finset.measurable_prod _ (fun j _ =>
    (continuumMagnetic_measurable r).comp (measurable_pi_apply j))
  have hmW : Measurable W := Complex.continuous_ofReal.measurable.comp (hmP.mul hmD)
  have pD (q : Q) : 0≤D q := Finset.prod_nonneg (fun _ _ => continuumMagnetic_nonneg ..)
  have pP (q : Q) : 0≤P q := Finset.prod_nonneg (fun _ _ => continuumMagnetic_nonneg ..)
  have bW (q : Q) : ‖W q‖≤D q := by
    change ‖((P q*D q:ℝ):ℂ)‖≤D q
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (pP q) (pD q))]
    exact mul_le_of_le_one_left (pD q) (Finset.prod_le_one (fun _ _ => continuumMagnetic_nonneg ..)
      (fun _ _ => continuumMagnetic_le_one hr.le _))
  have iD : Integrable D := Integrable.fintype_prod (fun _ => continuumMagnetic_integrable hr)
  have iW : Integrable W := iD.mono' hmW.aestronglyMeasurable (ae_of_all _ bW)
  refine ⟨hmW,iW,(integral_mono iW.norm iD bW).trans_eq ?_⟩
  change (∫ q : (MomentumNetwork.Chords T → ContinuumTransfer), ∏ j, continuumMagnetic r (q j)) = _
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : MomentumNetwork.Chords T) q => continuumMagnetic r q)]
  simp only [Finset.prod_const,Finset.card_univ]

/-- The same momentum-network wiring with continuous frequencies. -/
def continuumAmplitude (G : MomentumNetwork V E) (T : Finset E) (b : V→ContinuumTransfer)
    {N : V→ℕ} (B : (v : V) → Fin (N v+2) → (MomentumNetwork.Chords T→ContinuumTransfer) → ContinuumTransfer)
    (rev : (v : V) → Fin (N v+2) → Bool) (r u m : ℝ)
    (z : (MomentumNetwork.Chords T→ContinuumTransfer) × (V→ContinuumTransfer)) : ℂ :=
  wilsonJointFactors (continuumPhotonWord G T b r)
    (fun v q => continuumWord (fun j => B v j q) (rev v) u m) z

set_option maxHeartbeats 500000 in
/-- Each represented zero-temperature bare contraction is absolutely
integrable over all independent real loop momenta. The charged offsets
can be any measurable routed functions, including shared transfers. -/
theorem continuum_absolute (G : MomentumNetwork V E) (T : Finset E) (b : V→ContinuumTransfer)
    {N : V→ℕ} (B : (v : V) → Fin (N v+2) → (MomentumNetwork.Chords T→ContinuumTransfer) → ContinuumTransfer)
    (rev : (v : V) → Fin (N v+2) → Bool) (hB : ∀ v j, Measurable (B v j))
    {r u m : ℝ} (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let μ := Measure.pi (fun _ : MomentumNetwork.Chords T => (volume : Measure ContinuumTransfer))
    let ν := Measure.pi (fun _ : V => (volume : Measure ContinuumTransfer))
    Integrable (continuumAmplitude G T b B rev r u m) (μ.prod ν) ∧
      (∫ z, ‖continuumAmplitude G T b B rev r u m z‖ ∂μ.prod ν) ≤
        (∫ q, continuumMagnetic r q)^Fintype.card (MomentumNetwork.Chords T) *
          ∏ v, m⁻¹^(N v)*((π/m)*(∫ p, continuumHeat u p)) := by
  intro μ ν
  let Q := MomentumNetwork.Chords T → ContinuumTransfer
  let W : Q → ℂ := continuumPhotonWord G T b r
  let F (v : V) (q : Q) := continuumWord (fun j => B v j q) (rev v) u m
  let K (v : V) := m⁻¹^(N v)*((π/m)*(∫ k, continuumHeat u k))
  obtain ⟨hmW,iW,bW⟩ := continuum_photon_word G T b hr
  have mF (v : V) : Measurable (fun z : Q × ContinuumTransfer => F v z.1 z.2) :=
    word_measurable (X := Q × ContinuumTransfer) (N := N v)
      (fun (j : Fin (N v+2)) (z : Q × ContinuumTransfer) => B v j z.1) (rev v) u m
      (p := Prod.snd) measurable_snd (fun j => (hB v j).comp measurable_fst)
  have xF (v : V) (q : Q) := continuum_cycle_absolute (N := N v) (fun j => B v j q) (rev v) hu hm
  have joint := wilson_joint_factors_measure (V := V) (Z := Q) (X := fun _ => ContinuumTransfer)
    (w := W) (F := F) (fun _ => (volume : Measure ContinuumTransfer)) μ hmW iW mF
    (fun v q => (xF v q).1) K (fun v q => (xF v q).2)
  refine ⟨joint.1,joint.2.trans ?_⟩
  have hK (v : V) : 0≤K v :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _) (mul_nonneg (div_nonneg pi_pos.le hm.le)
      (integral_nonneg (fun k => (exp_pos _).le)))
  exact mul_le_mul_of_nonneg_right bW (Finset.prod_nonneg (fun v _ => hK v))

end UV.ThermalPair.Graph
