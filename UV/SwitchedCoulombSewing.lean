import UV.MovingIntervalFourier
import UV.NeutralTipCoulombModes
import UV.SwitchedReturnKilling
import UV.ContinueTwoBandFourier

/-! Instantaneous Gauss sewing between creation and annihilation on a
locked plane. Both charge positions and their common depth may vary in time. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.MovingChargedDepth UV.NeutralTipMaxwell UV.SectorPlane
open scoped RealInnerProductSpace
open private mode_nonneg from UV.NeutralTipCoulombModes

/-- Charge at x and opposite charge at x+z, sharing the same readout. -/
def pairCharge (p x z : Spatial) (r : ℝ) : ℂ :=
  (exp (-r*‖p‖):ℂ)*(twoBandDisplacementWave p x-twoBandDisplacementWave p (x+z))

private theorem charge_square (p x z : Spatial) (r : ℝ) :
    ‖pairCharge p x z r‖^2=2*exp (-(2*r*‖p‖))*(1-cos ⟪p,z⟫) := by
  have phase : twoBandDisplacementWave p (x+z)=twoBandDisplacementWave p x*twoBandDisplacementWave p z := by
    simp only [twoBandDisplacementWave,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [pairCharge,phase,←mul_one_sub,norm_mul,norm_mul,twoBand_displacement_wave_norm,one_mul,mul_pow,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,←exp_nat_mul,Complex.sq_norm,Complex.normSq_sub]
  simp only [Complex.normSq_eq_norm_sq,twoBand_displacement_wave_norm,one_pow,
    one_mul,Complex.conj_re]
  simp [twoBandDisplacementWave,Complex.exp_re,real_inner_comm z p]
  ring_nf

def pairCoulombSpectrum (δ : Fin 3→ℝ) (a b : ℝ) (X : ℝ→ℝ) (x z : ℝ→Spatial)
    (k : OrderedHopWinding) (ν : ℝ) : ℝ :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else
    ‖intervalAmplitude a b (fun t => pairCharge p (x t) (z t) (X t)) ν‖^2/(2*‖p‖^2)

/-- With the Gauss zero mode removed, angular-frequency integration of
the charge square returns exactly the time integral of the Coulomb mode. -/
theorem pair_coulomb_frequency (δ : Fin 3→ℝ) {a b : ℝ} (hab : a<b) (X : ℝ→ℝ)
    (x z : ℝ→Spatial) (mX : Measurable X) (mx : Measurable x) (mz : Measurable z)
    (hX : ∀ t,0≤X t) (k : OrderedHopWinding) :
    let f := pairCoulombSpectrum δ a b X x z k
    Integrable f ∧ (∫ ν,f ν)/(2*π) = ∫ t in Ioc a b,coulombMode δ (X t) (z t) k := by
  intro f
  by_cases h : k=0
  · subst k
    have zero : f=fun _ => 0 := by funext ν; simp [f,pairCoulombSpectrum]
    simp [zero,coulombMode]
  let p := orderedTorusMomentum δ k
  let Q := fun t => pairCharge p (x t) (z t) (X t)
  have mq : Measurable Q := by dsimp [Q,pairCharge,twoBandDisplacementWave]; fun_prop
  have bd (t) : ‖Q t‖≤2 := by
    change ‖(_ : ℂ)*(_-_)‖≤2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    have l := norm_sub_le (twoBandDisplacementWave p (x t)) (twoBandDisplacementWave p (x t+z t))
    simp only [twoBand_displacement_wave_norm,one_add_one_eq_two] at l
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith [mul_nonneg (hX t) (norm_nonneg p)]))).trans l
  obtain ⟨hi,parseval⟩ := interval_parseval hab Q mq 2 bd
  have formula : f=fun ν => ‖intervalAmplitude a b Q ν‖^2/(2*‖p‖^2) := by
    funext ν; simp only [f,pairCoulombSpectrum,if_neg h,Q,p]
  rw [formula]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,parseval,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : 2*π≠0),←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro q _
  change ‖pairCharge p (x q) (z q) (X q)‖^2/(2*‖p‖^2)=coulombMode δ (X q) (z q) k
  rw [charge_square,coulombMode,if_neg h]
  dsimp only [p]; ring

set_option maxHeartbeats 400000 in
/-- The summed canonical Gauss frequency contraction is the full time
occupation of the Coulomb energy. The inverse-depth clock may be unbounded
pointwise, provided it is integrable on the charged interval. -/
theorem pair_coulomb_occupation {d V a b : ℝ} (hd : 0<d) (hV : 0<V) (hab : a<b)
    (X : ℝ→ℝ) (x z : ℝ→Spatial) (mX : Measurable X) (mx : Measurable x) (mz : Measurable z)
    (hX : ∀ t,0≤X t) (pos : ∀ᵐ t ∂volume.restrict (Ioc a b),0<X t)
    (clock : IntegrableOn (fun t => (X t)⁻¹) (Ioc a b)) :
    let δ := fun _ : Fin 3 => d
    let F := fun k => (∫ ν,pairCoulombSpectrum δ a b X x z k ν)/(2*π)/V
    IntegrableOn (fun t => coulombEnergy δ V (X t) (z t)) (Ioc a b) ∧
      HasSum F (∫ t in Ioc a b,coulombEnergy δ V (X t) (z t)) := by
  intro δ F
  let μ := volume.restrict (Ioc a b)
  let K := fun k t => coulombMode δ (X t) (z t) k / V
  let E := fun t => coulombEnergy δ V (X t) (z t)
  have nonneg (k t) : 0≤K k t := div_nonneg (mode_nonneg δ (X t) (z t) k) hV.le
  have sm : ∀ᵐ t ∂μ,HasSum (fun k => K k t) (E t) := pos.mono fun t ht =>
    (coulomb_energy_bound (δ:=δ) hd (fun _ => le_rfl) hV ht (z t)).1.hasSum.div_const V
  have inputs : Measurable (fun t : ℝ => (X t,z t)) := mX.prodMk mz
  have me : Measurable E := Measurable.comp (f:=fun t : ℝ => (X t,z t))
    (g:=fun v : ℝ×Spatial => coulombEnergy δ V v.1 v.2) (measurable_coulomb_energy δ V) inputs
  have ic : Integrable (fun t => (X t)⁻¹) μ := clock
  have iE : Integrable E μ := (ic.const_mul (26/(V*d^3))).mono' me.aestronglyMeasurable (pos.mono fun t ht => by
    obtain ⟨_,hn,bd⟩ := coulomb_energy_bound (δ:=δ) hd (fun _ => le_rfl) hV ht (z t)
    exact (Real.norm_of_nonneg hn).le.trans bd)
  have mk (k) : Measurable (K k) := by
    by_cases hk : k=0 <;> simp only [K,coulombMode,hk,if_true,if_false] <;> fun_prop
  have maj : Integrable (fun t => ∑' k,K k t) μ := iE.congr (sm.mono fun _ h => h.tsum_eq.symm)
  have lim := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=K) (f:=E) K (fun k => (mk k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (nonneg k t)).le) (sm.mono fun _ h => h.summable)
    maj sm
  refine ⟨iE,?_⟩
  have eqn : F = fun k => ∫ t,K k t ∂μ := by
    funext k
    dsimp only [F,K,μ]
    rw [integral_div,(pair_coulomb_frequency δ hab X x z mX mx mz hX k).2]
  rw [eqn]; exact lim

/-- All powers of the actual Gauss frequency sewing are absorbed by half
the angular killing on the surviving interval, uniformly in the charge paths. -/
theorem angular_absorbs_gauss_sewing {ℓ : ℤ} (hl : ℓ≠0) {d V T : ℝ} (hd : 0<d)
    (hV : 0<V) (hT : 0≤T) (n : ℕ) :
    ∃ K>0, ∀ {a b : ℝ}, a<b → b-a≤T → ∀ (X : ℝ→ℝ) (x z : ℝ→Spatial),
    Measurable X → Measurable x → Measurable z → (∀ q,0≤X q) →
    let μ := volume.restrict (Ioc a b)
    let δ := fun _ : Fin 3 => d
    let A := ∫ q,(X q)⁻¹^8 ∂μ
    let G := ∑' k,(∫ ν,pairCoulombSpectrum δ a b X x z k ν)/(2*π)/V
    (∀ᵐ q ∂μ,X q∈Ioc (0:ℝ) 1) → Integrable (fun q => (X q)⁻¹^8) μ →
    G^n * exp (-((ℓ:ℝ)^2)*A) ≤ K*exp (-((ℓ:ℝ)^2/2)*A) := by
  let B := 26/(V*d^3)
  have hb : 0≤B := by dsimp [B]; positivity
  obtain ⟨K,hK,budget⟩ := angular_absorbs_coulomb hl hb hT n
  refine ⟨K,hK,?_⟩
  intro a b ab slab X x z mX mx mz nonnegative μ δ A G inUnit iA
  have ic : IntegrableOn (fun q => (X q)⁻¹) (Ioc a b) := iA.mono'
    mX.inv.aestronglyMeasurable (inUnit.mono fun q h => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr h.1.le)]
      exact le_self_pow₀ ((one_le_inv₀ h.1).mpr h.2) (by decide : (8:ℕ)≠0))
  obtain ⟨iE,sum⟩ := pair_coulomb_occupation hd hV ab X x z mX mx mz nonnegative
    (inUnit.mono fun _ h => h.1) ic
  change (∑' k,_)^n * _ ≤ _
  rw [sum.tsum_eq]
  apply budget X _ ab.le slab _ iE iA
  filter_upwards [inUnit] with q hq
  obtain ⟨_,hn,major⟩ := coulomb_energy_bound (δ:=δ) hd (fun _ => le_rfl) hV hq.1 (z q)
  exact ⟨hq,hn,major.trans (by dsimp only [B]; nlinarith only [hb])⟩

end UV.ClosedReturn
