import UV.SwitchedReturnWindingSum
import UV.NeutralTipGroundCharge

/-! Unmarked retraced heat masses. The power of one endpoint depth
suffices uniformly in the second endpoint, including coincident times. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal
open private density_cap from UV.SwitchedReturnHeat

def exchangeReturnMass (κ L r u : ℝ) :=
  ∫ a : OrderedHopWinding×Spatial,
    twoBandDisplacementDensity (sqrt (κ*r)) a.2 *
    twoBandDisplacementDensity (sqrt (κ*u)) (orderedHopLattice L a.1-a.2)
    ∂(Measure.count.prod volume)

private theorem density_formula {κ r : ℝ} (h : 0<κ*r) (z : Spatial) :
    twoBandDisplacementDensity (sqrt (κ*r)) z =
      ((4*π*(κ*r))^(3/2:ℝ))⁻¹*exp (-(‖z‖^2/(4*κ*r))) := by
  rw [twoBandDisplacementDensity,sq_sqrt h.le]
  congr 2; ring

/-- Sum over every net winding and integrate both linked Gaussian lifts.
One half of the Gaussian falloff pays for the lattice sum. The remaining
first-link Gaussian has an exact spatial integral independent of its depth. -/
theorem exchange_return_mass_bound {κ L : ℝ} (hk : 0<κ) (hL : 0<L) :
    ∃ C>0, ∀ r∈Ioc (0:ℝ) 1, ∀ u∈Ioc (0:ℝ) 1,
    0≤exchangeReturnMass κ L r u ∧ exchangeReturnMass κ L r u≤C*u^(-(3/2):ℝ) := by
  let G := orderedHopWindingGaussian ((32*κ)⁻¹) L 0
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  have hK : 0<K := by dsimp [K]; positivity
  let B := (2:ℝ)^(3/2:ℝ)
  have hB : 0<B := rpow_pos_of_pos (by norm_num) _
  have gpos (k) : 0≤G k := (exp_pos _).le
  have iG : Integrable G Measure.count := integrable_count_iff.mpr
    ((orderedHop_winding_summable (by positivity : 0<(32*κ)⁻¹) hL 0).congr
      fun k => (Real.norm_of_nonneg (gpos k)).symm)
  have gmass : 0≤∫ k,G k ∂Measure.count := integral_nonneg gpos
  refine ⟨B*K*(1+∫ k,G k ∂Measure.count),by positivity,?_⟩
  intro r hr u hu
  let H := twoBandDisplacementDensity (sqrt ((2*κ)*r))
  let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure Spatial)
  let F := fun a : OrderedHopWinding×Spatial =>
    twoBandDisplacementDensity (sqrt (κ*r)) a.2 *
    twoBandDisplacementDensity (sqrt (κ*u)) (orderedHopLattice L a.1-a.2)
  have pos (a) : 0≤F a := by dsimp [F,twoBandDisplacementDensity]; positivity
  have hr' := hr.1
  have hu' := hu.1
  have Hmass : (∫ z,H z)=1 := twoBand_displacement_density_mass (by positivity)
  have iH : Integrable H := Integrable.of_integral_ne_zero (by rw [Hmass]; norm_num)
  let P := fun t : ℝ => ((4*π*(κ*t))^(3/2:ℝ))⁻¹
  have pref : P u≤K*u^(-(3/2):ℝ) := by
    simpa only [twoBandDisplacementDensity,sq_sqrt (mul_pos hk hu').le,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
      mul_zero,neg_zero,exp_zero,mul_one,P,K] using density_cap hk hu' le_rfl (0:Spatial)
  have doubled (z : Spatial) : P r*exp (-(‖z‖^2/(8*κ*r)))=B*H z := by
    dsimp [H,B,P]
    rw [density_formula (by positivity),show 4*π*(2*κ*r)=2*(4*π*(κ*r)) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),mul_inv_rev,
      show 4*(2*κ)*r=8*κ*r by ring]
    field_simp
  have bd (a : OrderedHopWinding×Spatial) :
      F a ≤ (B*K*u^(-(3/2):ℝ))*(G a.1*H a.2) := by
    let v := orderedHopLattice L a.1
    let z := a.2
    let w := v-z
    have reserve := winding_reserve (b:=1) hk hr' hu' (by linarith [hr.2]) (by linarith [hu.2])
      (norm_nonneg v) z w (by simp [w])
    have drop : exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u)))≤exp (-(‖z‖^2/(8*κ*r))) :=
      exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))
    have wind : exp (-(‖v‖^2/(32*κ*1)))=G a.1 := by dsimp [G,orderedHopWindingGaussian,v]; simp; ring
    rw [wind] at reserve
    have both := mul_le_mul_of_nonneg_left (reserve.trans (mul_le_mul_of_nonneg_left drop (gpos _)))
      (show 0≤P r*P u by dsimp [P]; positivity)
    change twoBandDisplacementDensity _ z*twoBandDisplacementDensity _ w≤_
    rw [density_formula (mul_pos hk hr'),density_formula (mul_pos hk hu')]
    calc
      _ = P r*P u*exp (-(‖z‖^2/(4*κ*r)+‖w‖^2/(4*κ*u))) := by rw [neg_add,exp_add]; dsimp [P]; ring
      _ ≤ _ := both
      _ = P u*(G a.1*(B*H z)) := by rw [←doubled]; ring
      _ ≤ _ := by
        have gH : 0≤G a.1*(B*H z) := mul_nonneg (gpos _) (mul_nonneg hB.le (by dsimp [H,twoBandDisplacementDensity]; positivity))
        exact (mul_le_mul_of_nonneg_right pref gH).trans_eq (by dsimp [z]; ring)
  have ib := (iG.mul_prod iH).const_mul (B*K*u^(-(3/2):ℝ))
  have ml : Measurable (fun a : OrderedHopWinding×Spatial => orderedHopLattice L a.1) :=
    (measurable_of_countable (orderedHopLattice L)).comp measurable_fst
  have mf : Measurable F := by dsimp [F,twoBandDisplacementDensity]; fun_prop
  have fi := ib.mono' mf.aestronglyMeasurable (ae_of_all _ fun a =>
    (Real.norm_of_nonneg (pos a)).le.trans (bd a))
  refine ⟨integral_nonneg pos, (integral_mono fi ib bd).trans ?_⟩
  rw [integral_const_mul,integral_prod_mul,Hmass,mul_one]
  nlinarith only [mul_nonneg (mul_nonneg hB.le hK.le) (rpow_nonneg hu'.le (-(3/2):ℝ))]

/-- Joint measurability in the two endpoint depths before taking any
stationary expectation. -/
theorem exchange_return_mass_measurable (κ L : ℝ) :
    Measurable (fun q : ℝ×ℝ => exchangeReturnMass κ L q.1 q.2) := by
  let F := fun a : (ℝ×ℝ)×(OrderedHopWinding×Spatial) =>
    twoBandDisplacementDensity (sqrt (κ*a.1.1)) a.2.2 *
    twoBandDisplacementDensity (sqrt (κ*a.1.2)) (orderedHopLattice L a.2.1-a.2.2)
  have ml : Measurable (fun a : (ℝ×ℝ)×(OrderedHopWinding×Spatial) => orderedHopLattice L a.2.1) :=
    (measurable_of_countable (orderedHopLattice L)).comp (measurable_fst.comp measurable_snd)
  have mf : Measurable F := by dsimp [F,twoBandDisplacementDensity]; fun_prop
  exact (mf.stronglyMeasurable.integral_prod_right' (ν:=Measure.count.prod volume)).measurable

/-- The stationary quartic marginal of the normalized neutral mode has
every inverse moment strictly below five. -/
theorem exchange_stationary_inverse {q : ℝ} (hq : q<5) :
    Integrable (fun r : ℝ => r^(-q)) (quarticRadiusLaw neutralChargeDensity) := by
  obtain ⟨_,md,nn,⟨B,hB,bd⟩,_⟩ := neutral_density_data
  have power : IntegrableOn (fun r : ℝ => r^(4-q)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; linarith
  let major := (Ioc (0:ℝ) 1).indicator (fun r => B*r^(4-q))
  have im : Integrable major := (integrable_indicator_iff measurableSet_Ioc).mpr (power.const_mul B)
  rw [quarticRadiusLaw,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply im.integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have pos : 0<r := hr
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (nn r)),smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (nn r)) (rpow_nonneg pos.le _))]
  by_cases inside : r∈Ioc (0:ℝ) 1
  · have e : r^4*r^(-q)=r^(4-q) := by rw [←Real.rpow_natCast,←Real.rpow_add pos]; norm_num [sub_eq_add_neg]
    change _≤(Ioc (0:ℝ) 1).indicator _ r
    rw [indicator_of_mem inside,←e]
    nlinarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bd r pos))
      (mul_nonneg (pow_nonneg pos.le 4) (rpow_nonneg pos.le (-q)))]
  · have zero : neutralChargeDensity r=0 := by simp [neutralChargeDensity,physicalTipDensity,inside]
    simp [zero,major,inside]

set_option maxHeartbeats 600000 in
/-- Two retraced masses have an integrable pth power for 1<p<5/3.
The four endpoint depths may be correlated, including coincident times.
Only one stationary marginal from each pair enters the bound. -/
theorem exchange_direct_mass_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {κ L p : ℝ} (hk : 0<κ) (hL : 0<L) (hp : 1<p) (cap : p<5/3)
    (r u : Fin 2→Ω→ℝ) (mr : ∀ i,Measurable (r i)) (mu : ∀ i,Measurable (u i))
    (depth : ∀ᵐ ω ∂μ, ∀ i,r i ω∈Ioc (0:ℝ) 1 ∧ u i ω∈Ioc (0:ℝ) 1)
    (marginal : ∀ i,μ.map (u i)=quarticRadiusLaw neutralChargeDensity) :
    Integrable (fun ω => (exchangeReturnMass κ L (r 0 ω) (u 0 ω) *
      exchangeReturnMass κ L (r 1 ω) (u 1 ω))^p) μ := by
  obtain ⟨C,hC,bound⟩ := exchange_return_mass_bound hk hL
  have pp : 0<p := by linarith
  have budget (i : Fin 2) : Integrable (fun ω => (u i ω)^(-(3*p))) μ := by
    have h := exchange_stationary_inverse (q:=3*p) (by linarith)
    rw [←marginal i] at h
    exact (integrable_map_measure (g:=fun z : ℝ => z^(-(3*p))) (by fun_prop) (mu i).aemeasurable).mp h
  let m : Fin 2→Ω→ℝ := fun i ω => exchangeReturnMass κ L (r i ω) (u i ω)
  have meas (i : Fin 2) : Measurable (m i) := by
    let pair : Ω→ℝ×ℝ := fun ω => (r i ω,u i ω)
    have mp : Measurable pair := (mr i).prodMk (mu i)
    change Measurable ((fun q : ℝ×ℝ => exchangeReturnMass κ L q.1 q.2) ∘ pair)
    exact (exchange_return_mass_measurable κ L).comp mp
  apply (((budget 0).add (budget 1)).const_mul (C^(2*p))).mono' (by
    exact (((meas 0).mul (meas 1)).pow_const p).aestronglyMeasurable)
  filter_upwards [depth] with ω hω
  have h (i : Fin 2) : 0≤m i ω ∧ m i ω≤C*(u i ω)^(-(3/2):ℝ) := bound _ (hω i).1 _ (hω i).2
  have sqbound (i) : ((m i ω)^p)^2≤C^(2*p)*(u i ω)^(-(3*p)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (h i).1]
    have le := rpow_le_rpow (h i).1 (h i).2 (show 0≤p*(2:ℕ) by positivity)
    rw [Real.mul_rpow hC.le (rpow_nonneg (hω i).2.1.le _),←Real.rpow_mul (hω i).2.1.le] at le
    convert le using 1
    push_cast
    ring_nf
  rw [Real.norm_of_nonneg (rpow_nonneg (mul_nonneg (h 0).1 (h 1).1) _),
    Real.mul_rpow (h 0).1 (h 1).1]
  change (m 0 ω)^p*(m 1 ω)^p≤C^(2*p)*(_+_)
  nlinarith only [sqbound 0,sqbound 1,sq_nonneg ((m 0 ω)^p-(m 1 ω)^p),
    sq_nonneg ((m 0 ω)^p),sq_nonneg ((m 1 ω)^p)]

end UV.ClosedReturn
