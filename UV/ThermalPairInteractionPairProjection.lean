import UV.ThermalPairInteractionStanding
import UV.ThermalPairGraphLines

/-! Exact projection of the heat-smeared charged pair onto a real
transverse magnetic standing mode of the physical cubic torus. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real UV.SectorPlane
open scoped ComplexConjugate

/-- The two signed spatial transfers carried by a real standing wave. -/
def standingTransfer (k : NonzeroWave) (q : OrderedHopWinding) : ℂ :=
  amplitude k.val*(if q=k.val then 1 else 0)+conj (amplitude k.val)*(if q= -k.val then 1 else 0)

theorem standing_conjugate_character (k : NonzeroWave) (q : OrderedHopWinding) :
    (∫ t, conj (UnitAddTorus.mFourier q t)*conj (standingScalar k t) ∂haar)=standingTransfer k q := by
  simp_rw [←UnitAddTorus.mFourier_neg]
  rw [standing_character_coefficient,standingTransfer]
  have eq₁ : (k.val= -q)↔q= -k.val := ⟨fun e => neg_eq_iff_eq_neg.mp e.symm,
    fun e => (neg_eq_iff_eq_neg.mpr e).symm⟩
  have eq₂ : (-k.val= -q)↔q=k.val := by rw [neg_inj,eq_comm]
  simp only [eq₁,eq₂]
  exact add_comm ..

/-- Summing the two real quadratures conserves signed winding across
a bilinear contraction. The opposite label has the orthogonal phase. -/
theorem standing_transfer_sew (k : NonzeroWave) (p q : OrderedHopWinding) :
    let k' : NonzeroWave := ⟨-k.val,neg_ne_zero.mpr k.property⟩
    standingTransfer k p*standingTransfer k q+standingTransfer k' p*standingTransfer k' q =
      (if p=k.val then 1 else 0 : ℂ)*(if q= -k.val then 1 else 0)+
        (if p= -k.val then 1 else 0 : ℂ)*(if q=k.val then 1 else 0) := by
  intro k'
  let c : ℂ := (sqrt 2:ℂ)⁻¹
  have cc : conj c=c := by simp [c]
  have ci : conj (Complex.I*c)= -(Complex.I*c) := by rw [map_mul,Complex.conj_I,cc,neg_mul]
  have sq : c^2=(2:ℂ)⁻¹ := by
    dsimp only [c]
    rw [inv_pow,←Complex.ofReal_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have sew (P Q R S : ℂ) :
      (c*P+c*Q)*(c*R+c*S)+(Complex.I*c*Q+(-(Complex.I*c))*P)*(Complex.I*c*S+(-(Complex.I*c))*R)
        = P*S+Q*R := by
    calc
      _ = 2*c^2*(P*S+Q*R) := by
        linear_combination (c^2*(Q-P)*(S-R))*Complex.I_sq
      _ = _ := by rw [sq]; ring
  let P (u : OrderedHopWinding) : ℂ := if u=k.val then 1 else 0
  let Q (u : OrderedHopWinding) : ℂ := if u= -k.val then 1 else 0
  change (amplitude k.val*P p+conj (amplitude k.val)*Q p)*
      (amplitude k.val*P q+conj (amplitude k.val)*Q q)+
      (amplitude (-k.val)*Q p+conj (amplitude (-k.val))*(if p= -(-k.val) then 1 else 0))*
        (amplitude (-k.val)*Q q+conj (amplitude (-k.val))*(if q= -(-k.val) then 1 else 0))=
      P p*Q q+Q p*P q
  simp only [neg_neg]
  change (amplitude k.val*P p+conj (amplitude k.val)*Q p)*
      (amplitude k.val*P q+conj (amplitude k.val)*Q q)+
      (amplitude (-k.val)*Q p+conj (amplitude (-k.val))*P p)*
        (amplitude (-k.val)*Q q+conj (amplitude (-k.val))*P q)=P p*Q q+Q p*P q
  rcases amplitude_opposite k with ⟨ha,hb⟩|⟨ha,hb⟩
  · change amplitude k.val=c at ha
    change amplitude (-k.val)=Complex.I*c at hb
    rw [ha,hb,cc,ci]
    exact sew (P p) (Q p) (P q) (Q q)
  · change amplitude k.val=Complex.I*c at ha
    change amplitude (-k.val)=c at hb
    rw [ha,hb,ci,cc,add_comm]
    exact (sew (Q p) (P p) (Q q) (P q)).trans (add_comm ..)

/-- For the actual vector modes, the same opposite-winding rule holds
after summing the two polarizations of each quadrature. The factor left
by that sum is the common transverse projector on unit probe directions. -/
theorem standing_projector_sew {d : ℝ} (hd : 0<d) (k : NonzeroWave) (p q : OrderedHopWinding)
    (x y : UnitVector ChargeSpatialMomentum) :
    let k' : NonzeroWave := ⟨-k.val,neg_ne_zero.mpr k.property⟩
    let P := fun l : NonzeroWave => (∑ a : Fin 2,
      inner ℝ x.val (polarization hd (a,l)).val*inner ℝ (polarization hd (a,l)).val y.val : ℝ)
    standingTransfer k p*standingTransfer k q*(P k:ℂ)+
      standingTransfer k' p*standingTransfer k' q*(P k':ℂ) =
      ((if p=k.val then 1 else 0 : ℂ)*(if q= -k.val then 1 else 0)+
        (if p= -k.val then 1 else 0 : ℂ)*(if q=k.val then 1 else 0))*(P k:ℂ) := by
  intro k' P
  have e : P k'=P k := polarization_opposite hd k x.val y.val
  rw [e,←add_mul,standing_transfer_sew k p q]

/-- The sharp Fourier projection for arbitrary total charged winding.
The spatial spin direction is the same unit polarization as in the
magnetic Hamiltonian. -/
theorem standing_component_routing {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode)
    (p : OrderedHopWinding) (F : Fin 3 → ℂ) :
    (∫ z, conj (standingMode hd L j z)*(F z.1*conj (UnitAddTorus.mFourier p z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*standingTransfer j.2 p*∑ c, ((polarization hd j).val c:ℂ)*F c := by
  let V := L^3
  let w := vectorWave hd L j (standingScalar j.2)
  let G (z : Space) := conj (w z)*(F z.1*conj (UnitAddTorus.mFourier p z.2))
  have ig : Integrable G (Measure.count.prod haar) := by
    have co : Continuous G := (Complex.continuous_conj.comp w.continuous).mul
      (((continuous_of_discreteTopology (f:=F)).comp continuous_fst).mul
        ((Complex.continuous_conj.comp (UnitAddTorus.mFourier p).continuous).comp continuous_snd))
    exact co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (∫ z, conj (standingMode hd L j z)*(F z.1*conj (UnitAddTorus.mFourier p z.2)) ∂measure L)=
      ∫ z,G z ∂measure L := by
    apply integral_congr_ae
    filter_upwards [w.coeFn_toLp (p:=2) (𝕜:=ℂ) (measure L)] with z hz
    change conj ((ContinuousMap.toLp 2 _ ℂ w) z)*_ = _
    rw [hz]
  rw [eq,measure,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos hL 3).le,Complex.real_smul,
    integral_prod G ig,integral_count]
  have component (c : Fin 3) : (∫ t,G (c,t) ∂haar)=
      (((polarization hd j).val c/sqrt V:ℝ):ℂ)*F c*standingTransfer j.2 p := by
    rw [←standing_conjugate_character,←integral_const_mul]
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

theorem standing_spin_routing {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode)
    (p : OrderedHopWinding) (s t : Fin 2) :
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*conj (UnitAddTorus.mFourier p z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*standingTransfer j.2 p*spinPair (polarization hd j) s t := by
  simpa only [sum_spin_direction] using
    standing_component_routing hd hL j p (fun c => spinPair (direction (c,0)) s t)

private theorem standing_transfer_own (k : NonzeroWave) : standingTransfer k k.val=amplitude k.val := by
  have h : k.val≠-k.val := by
    intro e
    apply k.property
    funext i
    have v := congrFun e i
    change k.val i = -k.val i at v
    change k.val i = 0
    omega
  simp [standingTransfer,h]

/-- At the signed wave number of the standing mode, the coefficient
retains the original normalization by the physical volume. -/
theorem standing_component_projection {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode) (F : Fin 3 → ℂ) :
    (∫ z, conj (standingMode hd L j z)*(F z.1*conj (UnitAddTorus.mFourier j.2.val z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*amplitude j.2.val*∑ c, ((polarization hd j).val c:ℂ)*F c := by
  simpa only [standing_transfer_own] using standing_component_routing hd hL j j.2.val F

theorem standing_spin_projection {d L : ℝ} (hd : 0<d) (hL : 0<L) (j : MaxwellMode) (s t : Fin 2) :
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*conj (UnitAddTorus.mFourier j.2.val z.2)) ∂measure L)=
      (sqrt (L^3):ℂ)*amplitude j.2.val*spinPair (polarization hd j) s t := by
  simpa only [standing_transfer_own] using standing_spin_routing hd hL j j.2.val s t

/-- Spatial part of a charged pair-creation vertex at general internal
momenta. Both heat displacements remain at their own endpoints. -/
theorem standing_heat_pair_routing {L : ℝ} (hL : 0<L) (κ r : ℝ)
    (j : MaxwellMode) (p q : OrderedHopWinding) (s t : Fin 2) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*
      conj (heatCoefficient d (L^3) κ r (position L z) p*heatCoefficient d (L^3) κ r (position L z) q)) ∂measure L)=
      ((Graph.heat d (κ*r) p*Graph.heat d (κ*r) q/sqrt (L^3):ℝ):ℂ)*
        standingTransfer j.2 (p+q)*spinPair (polarization hd j) s t := by
  intro d hd
  let V := L^3
  let h := Graph.heat d (κ*r) p*Graph.heat d (κ*r) q/V
  have norm : (V:ℂ)=(sqrt V:ℂ)^2 := by rw [←Complex.ofReal_pow,sq_sqrt (pow_pos hL 3).le]
  have coeff (z : Space) :
      heatCoefficient d V κ r (position L z) p*heatCoefficient d V κ r (position L z) q =
        (h:ℂ)*UnitAddTorus.mFourier (p+q) z.2 := by
    dsimp only [heatCoefficient]
    rw [←physical_character hL,←physical_character hL,UnitAddTorus.mFourier_add]
    change _=((Graph.heat d (κ*r) p*Graph.heat d (κ*r) q/V:ℝ):ℂ)*_
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Graph.heat,Graph.radius]
    rw [norm]
    ring
  calc
    _ = ∫ z,(h:ℂ)*(conj (standingMode hd L j z)*(spinPair (direction z) s t*conj (UnitAddTorus.mFourier (p+q) z.2))) ∂measure L := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only
      rw [coeff z,map_mul,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [integral_const_mul,standing_spin_routing hd hL]
      change (h:ℂ)*((sqrt V:ℂ)*_*_)=
        ((Graph.heat d (κ*r) p*Graph.heat d (κ*r) q/sqrt V:ℝ):ℂ)*_*_
      simp only [h,Complex.ofReal_div,Complex.ofReal_mul]
      rw [norm]
      field_simp [Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (pow_pos hL 3)).ne']

theorem standing_heat_pair_projection {L : ℝ} (hL : 0<L) (κ r : ℝ) (j : MaxwellMode) (s t : Fin 2) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    (∫ z, conj (standingMode hd L j z)*(spinPair (direction z) s t*
      conj (heatCoefficient d (L^3) κ r (position L z) 0*heatCoefficient d (L^3) κ r (position L z) j.2.val)) ∂measure L)=
      ((exp (-(κ*r)*photonFrequency d j^2)/sqrt (L^3):ℝ):ℂ)*amplitude j.2.val*spinPair (polarization hd j) s t := by
  intro d hd
  have hz : orderedTorusMomentum (fun _ => d) (0:OrderedHopWinding)=0 := by
    ext i
    simp [orderedTorusMomentum]
  have zeroHeat : Graph.heat d (κ*r) 0=1 := by simp [Graph.heat,Graph.radius,hz]
  have e := standing_heat_pair_routing hL κ r j 0 j.2.val s t
  dsimp only at e
  rw [show Graph.heat (2*π/L) (κ*r) 0=1 from zeroHeat,one_mul,zero_add,standing_transfer_own] at e
  exact e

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
