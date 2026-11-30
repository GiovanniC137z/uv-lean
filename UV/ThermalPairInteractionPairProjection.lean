import UV.ThermalPairInteractionStanding

/-! Exact projection of the sharp (0,k) charged pair onto a real transverse
magnetic standing mode of the physical three-torus. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real UV.SectorPlane
open scoped ComplexConjugate

private theorem opposite_character (k : NonzeroWave) :
    (∫ t, conj (UnitAddTorus.mFourier k.val t)*conj (standingScalar k t) ∂haar)=amplitude k.val := by
  simp_rw [←UnitAddTorus.mFourier_neg]
  rw [standing_character_coefficient]
  have h : k.val≠-k.val := by
    intro e
    apply k.property
    funext i
    have v := congrFun e i
    change k.val i = -k.val i at v
    change k.val i = 0
    omega
  simp [h]

/-- The Fourier coefficient pairs precisely with the component of F along
the selected unit polarization, with one √V from physical normalization. -/
theorem standing_component_projection {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode) (F : Fin 3 → ℂ) :
    (∫ z, conj (standingMode hd L j z)*(F z.1*conj (UnitAddTorus.mFourier j.2.val z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*amplitude j.2.val*∑ c, ((polarization hd j).val c:ℂ)*F c := by
  let V := L^3
  let w := vectorWave hd L j (standingScalar j.2)
  let G (z : Space) := conj (w z)*(F z.1*conj (UnitAddTorus.mFourier j.2.val z.2))
  have ig : Integrable G (Measure.count.prod haar) := by
    have co : Continuous G := (Complex.continuous_conj.comp w.continuous).mul
      (((continuous_of_discreteTopology (f:=F)).comp continuous_fst).mul
        ((Complex.continuous_conj.comp (UnitAddTorus.mFourier j.2.val).continuous).comp continuous_snd))
    exact co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (∫ z, conj (standingMode hd L j z)*(F z.1*conj (UnitAddTorus.mFourier j.2.val z.2)) ∂measure L)=
      ∫ z,G z ∂measure L := by
    apply integral_congr_ae
    filter_upwards [w.coeFn_toLp (p:=2) (𝕜:=ℂ) (measure L)] with z hz
    change conj ((ContinuousMap.toLp 2 _ ℂ w) z)*_=_
    rw [hz]
  rw [eq,measure,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos hL 3).le,Complex.real_smul,
    integral_prod G ig,integral_count]
  have component (c : Fin 3) : (∫ t,G (c,t) ∂haar)=
      (((polarization hd j).val c/sqrt V:ℝ):ℂ)*F c*amplitude j.2.val := by
    rw [←opposite_character,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp only [G,w,vectorWave,ContinuousMap.coe_mk,V]
    rw [map_mul,Complex.conj_ofReal]
    ring
  simp_rw [component]
  have amp : (V:ℂ)=(sqrt V:ℂ)^2 := by rw [←Complex.ofReal_pow,sq_sqrt (pow_pos hL 3).le]
  have den := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (pow_pos hL 3)).ne'
  change (V:ℂ)*_= (sqrt V:ℂ)*_*_
  rw [amp,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  push_cast
  field_simp

private theorem sum_spin_direction (u : UnitVector ChargeSpatialMomentum) (s t : Fin 2) :
    (∑ c : Fin 3, (u.val c:ℂ)*spinPair (direction (c,0)) s t)=spinPair u s t := by
  fin_cases s <;> fin_cases t <;> simp [spinPair,direction,Fin.sum_univ_three,EuclideanSpace.single_apply] <;> ring

theorem standing_spin_projection {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode) (s t : Fin 2) :
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*conj (UnitAddTorus.mFourier j.2.val z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*amplitude j.2.val*spinPair (polarization hd j) s t := by
  simpa only [sum_spin_direction] using standing_component_projection hd hL j (fun c => spinPair (direction (c,0)) s t)

theorem standing_heat_pair_projection {L : ℝ} (hL : 0<L) (κ r : ℝ) (j : MaxwellMode) (s t : Fin 2) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*
      conj (heatCoefficient d (L^3) κ r (position L z) 0*heatCoefficient d (L^3) κ r (position L z) j.2.val)) ∂measure L)=
      ((exp (-(κ*r)*photonFrequency d j^2)/sqrt (L^3):ℝ):ℂ)*amplitude j.2.val*spinPair (polarization hd j) s t := by
  intro d hd
  let V := L^3
  let k := photonFrequency d j
  let h := exp (-(κ*r)*k^2)/V
  have zero : orderedTorusMomentum (fun _ => d) (0:OrderedHopWinding)=0 := by ext i; simp [orderedTorusMomentum]
  have coeff (z : Space) :
      heatCoefficient d V κ r (position L z) 0*heatCoefficient d V κ r (position L z) j.2.val=
        (h:ℂ)*UnitAddTorus.mFourier j.2.val z.2 := by
    rw [physical_character hL]
    simp only [heatCoefficient,zero,norm_zero,zero_pow (by decide : 2≠0),mul_zero,exp_zero,
      inner_zero_left,Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.ofReal_div,Complex.ofReal_one]
    change _*((((exp (-(κ*r)*k^2):ℝ):ℂ)/(sqrt V:ℂ))*_) = (h:ℂ)*_
    dsimp [h]
    push_cast
    rw [show (V:ℂ)=(sqrt V:ℂ)^2 by rw [←Complex.ofReal_pow,sq_sqrt (pow_pos hL 3).le]]
    ring
  have factor : (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*
      conj (heatCoefficient d V κ r (position L z) 0*heatCoefficient d V κ r (position L z) j.2.val)) ∂measure L)=
      ∫ z,(h:ℂ)*(conj (standingMode hd L j z)*(spinPair (direction z) s t*conj (UnitAddTorus.mFourier j.2.val z.2))) ∂measure L := by
    apply integral_congr_ae
    apply ae_of_all; intro z
    dsimp only
    rw [coeff z,map_mul,Complex.conj_ofReal]; ring
  rw [factor,integral_const_mul,standing_spin_projection hd hL]
  change (h:ℂ)*((sqrt V:ℂ)*_*_)=_
  dsimp only [h]
  push_cast
  have hv : (V:ℂ)=(sqrt V:ℂ)^2 := by rw [←Complex.ofReal_pow,sq_sqrt (pow_pos hL 3).le]
  change _/(V:ℂ)*((sqrt V:ℂ)*_*_)=_/(sqrt V:ℂ)*_*_
  rw [hv]
  field_simp [Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (pow_pos hL 3)).ne']
  dsimp only [k]; ring

/-- At every signed, nonzero wave number and either transverse unit
polarization, some pair of spin labels has a nonzero sharp projected
coefficient. -/
theorem standing_heat_pair_nonzero {L : ℝ} (hL : 0<L) (κ r : ℝ) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    ∃ s t : Fin 2, (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*
      conj (heatCoefficient d (L^3) κ r (position L z) 0*heatCoefficient d (L^3) κ r (position L z) j.2.val)) ∂measure L)≠0 := by
  intro d hd
  have nonzero : ∃ s t, spinPair (polarization hd j) s t≠0 := by
    by_contra! hz
    have w := unit_spin_pair_weight (polarization hd j)
    simp [spinPairWeight,hz] at w
  obtain ⟨s,t,hst⟩ := nonzero
  refine ⟨s,t,?_⟩
  rw [standing_heat_pair_projection hL κ r j s t]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_pos (exp_pos _) (sqrt_pos.mpr (pow_pos hL 3))).ne') (amplitude_nonzero _)) hst

end UV.ThermalPair.Smeared.Interaction.Cube
