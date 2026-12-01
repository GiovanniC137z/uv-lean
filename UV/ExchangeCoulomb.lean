import UV.SwitchedCoulombSewing

/-! Instantaneous Coulomb contraction of two simultaneous neutral pairs.
The modulus square includes the mixed charges and removes the Gauss zero mode. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set UV.SectorPlane UV.NeutralTipMaxwell UV.MovingChargedDepth
open private charge_square from UV.SwitchedCoulombSewing

def exchangeGaussMode (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) (k : OrderedHopWinding) :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else ‖pairCharge p (x 0) (z 0) r + pairCharge p (x 1) (z 1) r‖^2/(2*‖p‖^2)

def exchangeGaussEnergy (δ : Fin 3→ℝ) (V r : ℝ) (x z : Fin 2→Spatial) :=
  (∑' k,exchangeGaussMode δ r x z k)/V

private theorem gauss_nonneg (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) (k : OrderedHopWinding) :
    0≤exchangeGaussMode δ r x z k := by unfold exchangeGaussMode; split <;> positivity

/-- The full instantaneous squared charge has finite energy even with two
overlapping pairs. Displacements and both initial positions are arbitrary. -/
theorem exchange_gauss_energy_bound {δ : Fin 3→ℝ} {d V r : ℝ} (hd : 0<d) (spacing : ∀ i,d≤δ i)
    (hV : 0<V) (hr : 0<r) (x z : Fin 2→Spatial) :
    Summable (exchangeGaussMode δ r x z) ∧ 0≤exchangeGaussEnergy δ V r x z ∧
      exchangeGaussEnergy δ V r x z≤(104/(V*d^3))*r⁻¹ := by
  let E := fun i => coulombMode δ r (z i)
  have h i := coulomb_energy_bound hd spacing hV hr (z i)
  have bd (k) : exchangeGaussMode δ r x z k ≤ 2*(E 0 k+E 1 k) := by
    by_cases hk : k=0
    · simp [exchangeGaussMode,E,coulombMode,hk]
    let p := orderedTorusMomentum δ k
    let Q := fun i => pairCharge p (x i) (z i) r
    have sum := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Q 0) (Q 1)) 2
    have bound : ‖Q 0+Q 1‖^2≤2*(‖Q 0‖^2+‖Q 1‖^2) := by nlinarith only [sum,sq_nonneg (‖Q 0‖-‖Q 1‖)]
    have cut := div_le_div_of_nonneg_right bound (show 0≤2*‖p‖^2 by positivity)
    simp only [Q,charge_square] at cut
    simp only [exchangeGaussMode,E,coulombMode,if_neg hk]
    apply cut.trans_eq
    dsimp only [p]; ring
  have sm := ((h 0).1.add (h 1).1).mul_left (2:ℝ)
  have s := sm.of_nonneg_of_le (gauss_nonneg δ r x z) bd
  have est := s.tsum_le_tsum bd sm
  rw [tsum_mul_left,(h 0).1.tsum_add (h 1).1] at est
  have cost := div_le_div_of_nonneg_right est hV.le
  have eg : (2*((∑' k,E 0 k)+(∑' k,E 1 k)))/V =
      2*(coulombEnergy δ V r (z 0)+coulombEnergy δ V r (z 1)) := by dsimp [E,coulombEnergy]; ring
  rw [eg] at cost
  refine ⟨s,div_nonneg (tsum_nonneg (gauss_nonneg δ r x z)) hV.le,?_⟩
  change (∑' k,exchangeGaussMode δ r x z k)/V≤_
  apply cost.trans
  have add := mul_le_mul_of_nonneg_left (add_le_add (h 0).2.2 (h 1).2.2) (by norm_num : (0:ℝ)≤2)
  exact add.trans_eq (by ring)

private theorem gauss_time_measurable (δ : Fin 3→ℝ) (V : ℝ) (X : ℝ→ℝ)
    (x z : Fin 2→ℝ→Spatial) (mX : Measurable X) (mx : ∀ i,Measurable (x i)) (mz : ∀ i,Measurable (z i)) :
    Measurable (fun t => exchangeGaussEnergy δ V (X t) (fun i => x i t) (fun i => z i t)) := by
  have m (k) : Measurable (fun t => exchangeGaussMode δ (X t) (fun i => x i t) (fun i => z i t) k) := by
    by_cases hk : k=0 <;> simp only [exchangeGaussMode,hk,if_true,if_false,pairCharge,twoBandDisplacementWave] <;> fun_prop
  apply Measurable.div_const
  have ms := (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal
  convert ms using 1
  funext t
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (gauss_nonneg δ (X t) _ _ k)).symm

/-- On an occupied slab all finite powers of the *total* two-pair Coulomb
cost are absorbed by half of the single occupied angular killing. -/
theorem exchange_angular_absorbs_gauss {ℓ : ℤ} (hl : ℓ≠0) {d V T : ℝ} (hd : 0<d)
    (hV : 0<V) (hT : 0≤T) (n : ℕ) :
    ∃ K>0, ∀ {a b : ℝ}, a≤b → b-a≤T → ∀ (X : ℝ→ℝ) (x z : Fin 2→ℝ→Spatial),
    Measurable X → (∀ i,Measurable (x i)) → (∀ i,Measurable (z i)) →
    let μ := volume.restrict (Ioc a b)
    let A := ∫ t,(X t)⁻¹^8 ∂μ
    let E := fun t => exchangeGaussEnergy (fun _ => d) V (X t) (fun i => x i t) (fun i => z i t)
    (∀ᵐ t ∂μ,X t∈Ioc (0:ℝ) 1) → Integrable (fun t => (X t)⁻¹^8) μ →
    Integrable E μ ∧ (∫ t,E t ∂μ)^n*exp (-((ℓ:ℝ)^2)*A)≤K*exp (-((ℓ:ℝ)^2/2)*A) := by
  let B := 104/(V*d^3)
  have hb : 0≤B := by dsimp [B]; positivity
  obtain ⟨K,hK,keep⟩ := angular_absorbs_coulomb hl hb hT n
  refine ⟨K,hK,?_⟩
  intro a b ab gap X x z mX mx mz μ A E depth finite
  have bd : ∀ᵐ t ∂μ,0≤E t ∧ E t≤B*(X t)⁻¹ := depth.mono fun t ht =>
    (exchange_gauss_energy_bound hd (fun _ => le_rfl) hV ht.1 _ _).2
  have ie : Integrable E μ := (finite.const_mul B).mono' (gauss_time_measurable _ V X x z mX mx mz).aestronglyMeasurable (by
    filter_upwards [bd,depth] with t h ht
    rw [Real.norm_of_nonneg h.1]
    exact h.2.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ ((one_le_inv₀ ht.1).mpr ht.2) (by decide : (8:ℕ)≠0)) hb))
  refine ⟨ie,keep X E ab gap ?_ ie finite⟩
  filter_upwards [bd,depth] with t h ht
  exact ⟨ht,h.1,by linarith only [h.2,hb]⟩

/-- Fourier contraction of the combined time-dependent charge, including
both interference terms between the two occupations. -/
def exchangeGaussSpectrum (δ : Fin 3→ℝ) (a b : ℝ) (X : ℝ→ℝ) (x z : Fin 2→ℝ→Spatial)
    (k : OrderedHopWinding) (ν : ℝ) :=
  let p := orderedTorusMomentum δ k
  let Q := fun t => pairCharge p (x 0 t) (z 0 t) (X t) + pairCharge p (x 1 t) (z 1 t) (X t)
  if k=0 then 0 else ‖intervalAmplitude a b Q ν‖^2/(2*‖p‖^2)

set_option maxHeartbeats 450000 in
private theorem gauss_frequency (δ : Fin 3→ℝ) {a b : ℝ} (ab : a<b) (X : ℝ→ℝ)
    (x z : Fin 2→ℝ→Spatial) (mX : Measurable X) (mx : ∀ i,Measurable (x i)) (mz : ∀ i,Measurable (z i))
    (depth : ∀ t,0≤X t) (k : OrderedHopWinding) :
    Integrable (exchangeGaussSpectrum δ a b X x z k) ∧
    (∫ ν,exchangeGaussSpectrum δ a b X x z k ν)/(2*π)=
      ∫ t in Ioc a b,exchangeGaussMode δ (X t) (fun i => x i t) (fun i => z i t) k := by
  by_cases hz : k=0
  · have eq : exchangeGaussSpectrum δ a b X x z k=fun _ => 0 := by
      funext ν; simp [exchangeGaussSpectrum,hz]
    rw [eq]
    simp [exchangeGaussMode,hz]
  let p := orderedTorusMomentum δ k
  let Q := fun i t => pairCharge p (x i t) (z i t) (X t)
  have mq i : Measurable (Q i) := by dsimp [Q,pairCharge,twoBandDisplacementWave]; fun_prop
  have bound i t : ‖Q i t‖≤2 := by
    change ‖(_ : ℂ)*(_-_)‖≤2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    have est := norm_sub_le (twoBandDisplacementWave p (x i t)) (twoBandDisplacementWave p (x i t+z i t))
    simp only [twoBand_displacement_wave_norm,one_add_one_eq_two] at est
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (by nlinarith only [mul_nonneg (depth t) (norm_nonneg p)]))).trans est
  obtain ⟨hi,idn⟩ := interval_parseval ab (fun t => Q 0 t+Q 1 t) ((mq 0).add (mq 1)) 4
    (fun t => (norm_add_le (Q 0 t) (Q 1 t)).trans (by linarith only [bound 0 t,bound 1 t]))
  have formula : exchangeGaussSpectrum δ a b X x z k =
      fun ν => ‖intervalAmplitude a b (fun t => Q 0 t+Q 1 t) ν‖^2/(2*‖p‖^2) := by
    funext ν; simp only [exchangeGaussSpectrum,if_neg hz,p,Q]
  rw [formula]
  simp only [exchangeGaussMode,if_neg hz]
  refine ⟨hi.div_const _,?_⟩
  change (∫ ν,‖intervalAmplitude a b (fun t => Q 0 t+Q 1 t) ν‖^2/(2*‖p‖^2))/(2*π)=
    ∫ t in Ioc a b,‖Q 0 t+Q 1 t‖^2/(2*‖p‖^2)
  rw [integral_div,idn,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : 2*π≠0),integral_div]

/-- Integrating the combined two-pair frequency square on all nonzero
lattice modes gives exactly the time integral of the full instantaneous
energy whenever the inverse-depth clock is integrable on that interval. -/
theorem exchange_gauss_occupation {d V a b : ℝ} (hd : 0<d) (hV : 0<V) (ab : a<b)
    (X : ℝ→ℝ) (x z : Fin 2→ℝ→Spatial) (mX : Measurable X)
    (mx : ∀ i,Measurable (x i)) (mz : ∀ i,Measurable (z i)) (nn : ∀ t,0≤X t)
    (depth : ∀ᵐ t ∂volume.restrict (Ioc a b),0<X t)
    (clock : IntegrableOn (fun t => (X t)⁻¹) (Ioc a b)) :
    let δ := fun _ : Fin 3 => d
    let E := fun t => exchangeGaussEnergy δ V (X t) (fun i => x i t) (fun i => z i t)
    IntegrableOn E (Ioc a b) ∧
      HasSum (fun k => (∫ ν,exchangeGaussSpectrum δ a b X x z k ν)/(2*π)/V) (∫ t in Ioc a b,E t) := by
  intro δ E
  let μ := volume.restrict (Ioc a b)
  let K := fun k t => exchangeGaussMode δ (X t) (fun i => x i t) (fun i => z i t) k/V
  have nonneg k t : 0≤K k t := div_nonneg (gauss_nonneg ..) hV.le
  have sum : ∀ᵐ t ∂μ,HasSum (fun k => K k t) (E t) := depth.mono fun t h =>
    (exchange_gauss_energy_bound hd (fun _ => le_rfl) hV h _ _).1.hasSum.div_const V
  have ie : Integrable E μ := (clock.const_mul (104/(V*d^3))).mono' (gauss_time_measurable _ V X x z mX mx mz).aestronglyMeasurable
    (depth.mono fun t ht => by
      obtain ⟨_,hn,h⟩ := exchange_gauss_energy_bound hd (fun _ => le_rfl) hV ht (fun i => x i t) (fun i => z i t)
      exact (Real.norm_of_nonneg hn).le.trans h)
  have mk k : Measurable (K k) := by
    by_cases hk : k=0 <;> simp only [K,exchangeGaussMode,hk,if_true,if_false,pairCharge,twoBandDisplacementWave] <;> fun_prop
  have maj : Integrable (fun t => ∑' k,K k t) μ := ie.congr (sum.mono fun _ h => h.tsum_eq.symm)
  have result := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=K) (f:=E) K
    (fun k => (mk k).aestronglyMeasurable) (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (nonneg k t)).le)
    (sum.mono fun _ h => h.summable) maj sum
  refine ⟨ie,?_⟩
  convert result using 1
  funext k
  rw [(gauss_frequency δ ab X x z mX mx mz nn k).2]
  exact (integral_div ..).symm

/-- Along all three short gaps, the integrated physical scalar cost is
nonnegative and tends to zero at least as fast as r⁷ on the confined
radial window. Only the lower depth bound is needed. -/
theorem exchange_gauss_short_cost {d V T r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<r)
    (time : T∈Icc 0 (6*r^8)) (X : ℝ→ℝ) (x z : Fin 2→ℝ→Spatial)
    (mX : Measurable X) (mx : ∀ i,Measurable (x i)) (mz : ∀ i,Measurable (z i))
    (depth : ∀ᵐ t ∂volume.restrict (Ioc 0 T),r/2≤X t) :
    let E := fun t => exchangeGaussEnergy (fun _ => d) V (X t) (fun i => x i t) (fun i => z i t)
    IntegrableOn E (Ioc 0 T) ∧ (∫ t in Ioc 0 T,E t)∈Icc 0 (1248/(V*d^3)*r^7) := by
  intro E
  let B := 104/(V*d^3)
  have hb : 0≤B := by dsimp [B]; positivity
  let μ := volume.restrict (Ioc 0 T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have bd : ∀ᵐ t ∂μ,0≤E t ∧ E t≤B*(2/r) := depth.mono fun t ht => by
    have pos := (half_pos hr).trans_le ht
    have h := (exchange_gauss_energy_bound hd (fun _ => le_rfl) hV pos (fun i => x i t) (fun i => z i t)).2
    have inv : (X t)⁻¹≤2/r := (inv_anti₀ (half_pos hr) ht).trans_eq (by field_simp)
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left inv hb)⟩
  have ie : Integrable E μ := (integrable_const (B*(2/r))).mono' (gauss_time_measurable _ V X x z mX mx mz).aestronglyMeasurable
    (bd.mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨ie,integral_nonneg_of_ae (bd.mono fun _ h => h.1),?_⟩
  have upper := integral_mono_ae ie (integrable_const (B*(2/r))) (bd.mono fun _ h => h.2)
  have mass : μ.real univ=T := by simp [μ,measureReal_def,ENNReal.toReal_ofReal time.1]
  rw [integral_const,mass,smul_eq_mul] at upper
  apply upper.trans ((mul_le_mul_of_nonneg_right time.2 (by positivity)).trans_eq ?_)
  dsimp [B]; field_simp; ring

end UV.ClosedReturn
