import UV.OpticalBulkGraph
import UV.OpticalVolumeHeatLaw

/-! Unsplit bulk momentum rows on the common optical radius, with the
whole-lattice charged vacuum slot product and the neutral Hardy path tilt. -/

noncomputable section
namespace UV.OpticalBulk
open MeasureTheory Real Set UV.SectorPlane UV.OpticalPairVolume Filter
open scoped ENNReal

open private UV.OpticalPairVolume.pathVacuum_one_le from UV.OpticalVolumeRadial
open private UV.OpticalBulk.upper UV.OpticalBulk.upper_budget UV.OpticalBulk.boxConstant
  UV.OpticalBulk.cost_sum from UV.OpticalBulkMomentum
open private UV.OpticalBulk.momentum_integral UV.OpticalBulk.sine_measurable from UV.OpticalBulkGraph

/-- For an endpoint held fixed during the momentum integration the two
depths may independently approach zero. There is no path-minimum cost. -/
theorem fixed_endpoint_uniform {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hsupp : ∀ y≤0, h y=0) {d A : ℝ} (hd : 0<d) (δ : Fin 3 → ℝ)
    (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ a∈Ioc (0:ℝ) A, ∀ b∈Ioc (0:ℝ) A,
      (∫⁻ q, measuredLine h δ (fun _ => a) (fun _ => b) q ∂momentumMeasure) ≤ C := by
  obtain ⟨D,hD,vertex⟩ := sineEndpoint_bound hh hc hsupp
  let B := ENNReal.ofReal (UV.OpticalBulk.boxConstant d A)
  refine ⟨ENNReal.ofReal (D^2)*(B+B),by dsimp [B]; finiteness,?_⟩
  intro a ha b hb
  rw [UV.OpticalBulk.momentum_integral (measuredLine_measurable hh.continuous hsupp δ measurable_const measurable_const
    (fun _ => ha.1) (fun _ => hb.1))]
  let w := fun n (k : OrderedHopWinding) => UV.OpticalBulk.upper (if n=0 then a else b) ‖orderedTorusMomentum δ k‖
  have hmeas (n : ℕ) (k : OrderedHopWinding) : Measurable (Function.uncurry (w n k)) := by
    change Measurable (fun z : ℝ × ℝ => UV.OpticalBulk.upper _ ‖orderedTorusMomentum δ k‖ z.1 z.2)
    unfold UV.OpticalBulk.upper endpointSquare
    fun_prop
  have bw : cost (fun k η ν => w 0 k η ν + w 1 k η ν) ≤ B+B := by
    have eq := UV.OpticalBulk.cost_sum (s:=Finset.range 2) w hmeas
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at eq
    rw [eq]
    exact add_le_add (UV.OpticalBulk.upper_budget hd ha.1 ha.2 δ hδ) (UV.OpticalBulk.upper_budget hd hb.1 hb.2 δ hδ)
  have bound (k : OrderedHopWinding) (hk : k≠0) (η ν : ℝ) :
      sineLine h δ (fun _ _ _ => a) (fun _ _ _ => b) k η ν ≤
      ENNReal.ofReal (D^2)*(w 0 k η ν+w 1 k η ν) := by
    let P := ‖orderedTorusMomentum δ k‖
    have hp := hd.trans_le (ordered_torus_gap hd hδ hk)
    have den : 0<ν^2+P^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp)
    have cap {c : ℝ} (hpos : 0<c) : (sineEndpoint h c P η)^2 ≤ D^2*endpointSquare c P η := by
      have hE : 0≤endpointSquare c P η := by unfold endpointSquare; positivity
      simpa only [mul_pow,sq_sqrt hE] using pow_le_pow_left₀ (abs_nonneg _) (vertex hpos P η) 2
    have cs : sineEndpoint h a P η*sineEndpoint h b P η ≤ D^2*(endpointSquare a P η + endpointSquare b P η) := by
      nlinarith only [sq_nonneg (sineEndpoint h a P η-sineEndpoint h b P η),cap ha.1,cap hb.1,
        sq_nonneg (sineEndpoint h a P η),sq_nonneg (sineEndpoint h b P η)]
    dsimp only [sineLine,w,UV.OpticalBulk.upper]
    simp only [one_ne_zero,↓reduceIte,←add_mul]
    have haE : 0≤endpointSquare a P η := by unfold endpointSquare; have := ha.1; positivity
    have hbE : 0≤endpointSquare b P η := by unfold endpointSquare; have := hb.1; positivity
    rw [←ENNReal.ofReal_add haE hbE,←ENNReal.ofReal_mul (add_nonneg haE hbE),←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_assoc,←div_eq_mul_inv]
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) (add_nonneg haE hbE)) cs den (le_add_of_nonneg_right (sq_nonneg η))
  apply (cost_mono bound).trans
  rw [cost_scale _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left' bw _

private theorem row_measurable {X : Type*} [MeasurableSpace X] {h : ℝ → ℝ} (hh : Continuous h)
    (hs : ∀ y≤0, h y=0) (δ : Fin 3 → ℝ) {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ x, 0<a x) (pb : ∀ x, 0<b x) {q : X → BulkMomentum} (hq : Measurable q) :
    Measurable (fun x => measuredLine h δ (fun _ => a x) (fun _ => b x) (q x)) := by
  let P := fun x => ‖orderedTorusMomentum δ (q x).1‖
  have hP : Measurable P := (measurable_of_countable (fun k => ‖orderedTorusMomentum δ k‖)).comp hq.fst
  have mark {v : X → ℝ} (hv : Measurable v) (pv : ∀ x, 0<v x) :
      Measurable (fun x => sineEndpoint h (v x) (P x) (q x).2.1) := by
    simp only [sineEndpoint,sineReadout_scaling hs (pv _)]
    have sm := UV.OpticalBulk.sine_measurable h hh
    fun_prop
  unfold measuredLine sineLine
  apply Measurable.ite ((measurableSet_singleton (0 : OrderedHopWinding)).preimage hq.fst) measurable_const
  exact (((mark ha pa).mul (mark hb pb)).div
    (((hq.snd.snd.pow_const 2).add (hP.pow_const 2)).add (hq.snd.fst.pow_const 2))).ennreal_ofReal

/-- The path vacuum times arbitrary finite unsplit insertions, before radial
and bulk momentum integration. The radius is evaluated at the specified slab times. -/
def neutralVacuumInsertions {ι : Type*} [Fintype ι] {T : ℝ} (t t' : ι → Icc (0:ℝ) T)
    (h : ℝ → ℝ) (δ : Fin 3 → ℝ) (m v κ α L γ : ℝ) (j : ℕ)
    (z : RadialHistory T × (ι → BulkMomentum)) : ℝ≥0∞ :=
  ENNReal.ofReal (pathVacuum m T v κ α L j z.1) *
    ∏ i, measuredLine h δ (fun _ => (z.1.val (t i))^γ) (fun _ => (z.1.val (t' i))^γ) (z.2 i)

/-- Neutral path integration of the actual charged vacuum product with
unsplit optical bulk endpoints at any times on the slab. The only geometric
support assumption on the finite reference law is the collar's outer radius
one. There is no logarithmic moment or tip-avoidance assumption. -/
theorem neutral_vacuum_bulk_rows {ι : Type*} [Fintype ι] {T m κ α L γ : ℝ} (hT : 0≤T)
    (hm : 0<m) (hk : 0<κ) (ha : 0<α) (hL : 1≤L) (hγ : 0≤γ) (v : ℝ) (j : ℕ)
    (subcrit : ((3+(j:ℝ))*α/2)<2) (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (collar : ∀ᵐ r ∂ν, ∀ z∈Icc 0 T, r.val z≤1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0)
    {d : ℝ} (hd : 0<d) (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ t t' : ι → Icc (0:ℝ) T,
    (∫⁻ z, neutralVacuumInsertions t t' h δ m v κ α L γ j z
      ∂(neutralRadialLaw ν).prod (Measure.pi (fun _ => momentumMeasure))) ≤ C := by
  let μ := neutralRadialLaw ν
  letI : IsProbabilityMeasure μ := neutral_law_probability hT ν
  have cap : ∀ᵐ r ∂μ, ∀ z∈Icc 0 T, r.val z≤1 := (tilted_absolutelyContinuous ν _).ae_le collar
  obtain ⟨_,_,estimate⟩ := sharp_vacuum_upper_of_hardy (v:=v) hm hT hk ha zero_lt_one j subcrit μ cap
    (neutral_hardy_moment hT ν (η:=1) (by norm_num))
  have finite := (estimate hL).1
  have posF := fun r => zero_le_one.trans (UV.OpticalPairVolume.pathVacuum_one_le hm hT hk ha hL v j r)
  let V := fun r => ENNReal.ofReal (pathVacuum m T v κ α L j r)
  have vf : (∫⁻ r, V r ∂μ)<⊤ := (hasFiniteIntegral_iff_ofReal (ae_of_all _ posF)).mp finite.hasFiniteIntegral
  obtain ⟨B,hB,budget⟩ := fixed_endpoint_uniform (A:=1) hh hc hsupp hd δ hδ
  refine ⟨B^(Fintype.card ι)*(∫⁻ r, V r ∂μ),ENNReal.mul_lt_top (by finiteness) vf,?_⟩
  intro t t'
  let coord (u : Icc (0:ℝ) T) (r : RadialHistory T) := (r.val u)^γ
  have coordm (u : Icc (0:ℝ) T) : Measurable (coord u) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable.pow_const _
  have coordp (u : Icc (0:ℝ) T) (r : RadialHistory T) : 0<coord u r := rpow_pos_of_pos (r.property u u.property) _
  have measurableF : Measurable (neutralVacuumInsertions t t' h δ m v κ α L γ j) :=
    ((measurable_pathVacuum hm hT hk ha hL v j).ennreal_ofReal.comp measurable_fst).mul
      (Finset.measurable_prod Finset.univ fun i _ => row_measurable hh.continuous hsupp δ
        ((coordm (t i)).comp measurable_fst) ((coordm (t' i)).comp measurable_fst)
        (fun x => coordp (t i) x.1) (fun x => coordp (t' i) x.1) ((measurable_pi_apply i).comp measurable_snd))
  rw [lintegral_prod _ measurableF.aemeasurable,←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [cap] with r hcap
  have ub (u : Icc (0:ℝ) T) : coord u r ≤ 1 := rpow_le_one (r.property u u.property).le (hcap u u.property) hγ
  let f := fun i => measuredLine h δ (fun _ => coord (t i) r) (fun _ => coord (t' i) r)
  have mf (i) : Measurable (f i) := measuredLine_measurable hh.continuous hsupp δ measurable_const measurable_const
    (fun _ => coordp (t i) r) (fun _ => coordp (t' i) r)
  change (∫⁻ x : ι → BulkMomentum, V r*∏ i, f i (x i) ∂Measure.pi (fun _ => momentumMeasure)) ≤ B^(Fintype.card ι)*V r
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,UV.network_lintegral_fintype_prod _ _ mf,mul_comm]
  apply mul_le_mul_right'
  rw [←Finset.card_univ (α:=ι),←Finset.prod_const]
  exact Finset.prod_le_prod' (fun i _ => budget _ ⟨coordp _ _,ub _⟩ _ ⟨coordp _ _,ub _⟩)

abbrev SlabInsertionTimes (ι : Type*) := ι × Bool → ℝ

def slabTimesMeasure (ι : Type*) [Fintype ι] (T : ℝ) : Measure (SlabInsertionTimes ι) :=
  Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) T))

def timeAt {T : ℝ} (hT : 0≤T) {ι : Type*} (t : SlabInsertionTimes ι) (b : Bool)
    (i : ι) := projIcc 0 T hT (t (i,b))

/-- Integration over every endpoint's actual slab Lebesgue time also
converges, on the same cubic torus as the charged slots. -/
theorem neutral_vacuum_bulk_slab {ι : Type*} [Fintype ι] {T m κ α L γ : ℝ} (hT : 0≤T)
    (hm : 0<m) (hk : 0<κ) (ha : 0<α) (hL : 1≤L) (hγ : 0≤γ) (v : ℝ) (j : ℕ)
    (subcrit : ((3+(j:ℝ))*α/2)<2) (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (collar : ∀ᵐ r ∂ν, ∀ z∈Icc 0 T, r.val z≤1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0) :
    let δ := fun _ : Fin 3 => 2*π/L
    (∫⁻ z, neutralVacuumInsertions (timeAt hT z.1 false) (timeAt hT z.1 true) h δ m v κ α L γ j z.2
      ∂(slabTimesMeasure ι T).prod ((neutralRadialLaw ν).prod (Measure.pi (fun _ => momentumMeasure)))) < ⊤ := by
  intro δ
  let μ := neutralRadialLaw ν
  letI : IsProbabilityMeasure μ := neutral_law_probability hT ν
  letI : IsFiniteMeasure (slabTimesMeasure ι T) := by unfold slabTimesMeasure; infer_instance
  have dpos : 0<2*π/L := div_pos (mul_pos (by norm_num) pi_pos) (zero_lt_one.trans_le hL)
  obtain ⟨C,hC,uniform⟩ := neutral_vacuum_bulk_rows (ι:=ι) hT hm hk ha hL hγ v j subcrit ν collar
    hh hc hsupp dpos δ (fun _ => le_rfl)
  let Z := SlabInsertionTimes ι × RadialHistory T × (ι → BulkMomentum)
  let ev (i : ι) (b : Bool) (z : Z) := (z.2.1.val (timeAt hT z.1 b i))^γ
  have ep (i : ι) (b : Bool) (z : Z) : 0<ev i b z :=
    rpow_pos_of_pos (z.2.1.property _ (timeAt hT z.1 b i).property) _
  have em (i : ι) (b : Bool) : Measurable (ev i b) := by
    have evalm : Measurable (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
    exact (evalm.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_subtype_coe.comp ((continuous_projIcc (h:=hT)).measurable.comp
        ((measurable_pi_apply (i,b)).comp measurable_fst))))).pow_const _
  have mf : Measurable (fun z : Z => neutralVacuumInsertions (timeAt hT z.1 false) (timeAt hT z.1 true)
      h δ m v κ α L γ j z.2) :=
    ((measurable_pathVacuum hm hT hk ha hL v j).ennreal_ofReal.comp (measurable_fst.comp measurable_snd)).mul
      (Finset.measurable_prod Finset.univ fun i _ => row_measurable hh.continuous hsupp δ
        (em i false) (em i true) (ep i false) (ep i true)
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  rw [lintegral_prod _ mf.aemeasurable]
  exact (lintegral_mono (fun t => uniform (timeAt hT t false) (timeAt hT t true))).trans_lt
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top hC (measure_lt_top _ _))

end UV.OpticalBulk
