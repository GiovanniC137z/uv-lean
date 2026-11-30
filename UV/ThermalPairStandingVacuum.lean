import UV.ThermalPairStandingMomentum
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removal of the thermal circle in the free two-current coefficient at
fixed cubic volume, including varying signed Matsubara indices. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real MeasureTheory Filter UV.SectorPlane CARTrace
open scoped Topology

/-- The free Gibbs state centers the full standing current. The connected
two-current response thus includes the static frequency with no subtraction. -/
theorem free_current_mean_zero {β L m κ r : ℝ} (hβ : 0<β) (hL : 0<L) (hm : 0<m)
    (hu : 0<κ*r) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    gibbs β d m (projection d (L^3) κ r (position L) direction (standingMode hd L j)) = 0 := by
  intro d hd
  let G := gibbsFunctional hβ hd hm
  have current := standing_current_sharp_sum hL hu j
  have row (a : SharpCurrentLabel) : G (sharpCurrentOp hd L κ r j a) = 0 := by
    let x := (sharpCurrentLetters a).1
    let y := (sharpCurrentLetters a).2
    have z : delta x y = 0 := by
      cases b : a.1.2 <;> simp [x,y,sharpCurrentLetters,b,delta]
    have pair := thermal_word_wick hβ hd hm 2 [x,y] (by simp)
    have van : gibbs β d m (CARTrace.operator x * CARTrace.operator y) = 0 := by
      simpa [word,wickValue,partnerSum,z] using pair
    change gibbs β d m (sharpCurrentScalar hd L κ r j a • (CARTrace.operator x * CARTrace.operator y)) = 0
    rw [gibbs_smul,van,mul_zero]
  change G _ = 0
  rw [←current.2,G.map_tsum current.1.of_norm]
  simp only [row,tsum_zero]

/-- The physical Fourier integral is the normalized one-winding torus sum.
The coefficient 2 is the actual Pauli trace in the unit polarization. -/
theorem free_current_lattice_formula {β L m κ r : ℝ} (hβ : 0<β) (hL : 0<L) (hm : 0<m)
    (hu : 0<κ*r) (j : MaxwellMode) (q : ℤ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let ν := 2*π/β*(q:ℝ)
    (∫ τ in (0:ℝ)..β, carrierPhase β q τ * freeCurrentTime β d m L κ r hd j τ) =
      (((2/L^3) * ∑' p,thermalPairLine β d (κ*r) m ν p (j.2.val-p) : ℝ):ℂ) := by
  intro d hd ν
  rw [(standing_current_fourier hβ hL hm hu j q).2,←Complex.ofReal_tsum]
  exact congrArg Complex.ofReal (standing_response_momentum hβ hL hm hu j ν).2.2

theorem pair_propagator_cap {m D : ℝ} (hm : 0<m) (hD : 2*m ≤ D) (ν : ℝ) :
    0 < 2*D/(ν^2+D^2) ∧ 2*D/(ν^2+D^2) ≤ m⁻¹ := by
  have pos : 0<D := (mul_pos (by norm_num) hm).trans_le hD
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [mul_right_comm m⁻¹,inv_mul_cancel₀ hm.ne',one_mul]
  nlinarith only [sq_nonneg ν,mul_le_mul_of_nonneg_right hD pos.le]

private theorem vacuum_cap {m u : ℝ} (hm : 0<m) (hu : 0≤u) (d ν : ℝ) (p q : OrderedHopWinding) :
    0 < vacuumPairLine d u m ν p q ∧ vacuumPairLine d u m ν p q ≤ Graph.heat d u p * m⁻¹ := by
  have h (x : OrderedHopWinding) : 0 < Graph.heat d u x ∧ Graph.heat d u x ≤ 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _))⟩
  have cap := pair_propagator_cap hm (pair_gap_lower hm.le d (0,p) (0,q)) ν
  let w := Graph.heat d u p * Graph.heat d u q
  have hw : 0<w := mul_pos (h p).1 (h q).1
  have small : w ≤ Graph.heat d u p := mul_le_of_le_one_right (h p).1.le (h q).2
  have sq : w^2 ≤ Graph.heat d u p := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hw.le (small.trans (h p).2)).trans small
  exact ⟨mul_pos (sq_pos_of_pos hw) cap.1,mul_le_mul sq cap.2 cap.1.le (h p).1.le⟩

theorem vacuum_pair_sum {d u m : ℝ} (hd : 0<d) (hu : 0<u) (hm : 0<m)
    (ν : ℝ) (k : OrderedHopWinding) :
    Summable (fun p => vacuumPairLine d u m ν p (k-p)) ∧
      0 < ∑' p,vacuumPairLine d u m ν p (k-p) := by
  have S := ((Graph.heat_summable hd hu).mul_right m⁻¹).of_nonneg_of_le
    (fun p => (vacuum_cap hm hu.le d ν p (k-p)).1.le) (fun p => (vacuum_cap hm hu.le d ν p (k-p)).2)
  exact ⟨S,S.tsum_pos (fun p => (vacuum_cap hm hu.le d ν p (k-p)).1.le) 0 (vacuum_cap hm hu.le d ν 0 (k-0)).1⟩

private theorem thermal_limit {d u m ν : ℝ} (hm : 0<m) (p q : OrderedHopWinding)
    {ω : ℝ → ℝ} (hω : Tendsto ω atTop (𝓝 ν)) :
    Tendsto (fun β => thermalPairLine β d u m (ω β) p q) atTop (𝓝 (vacuumPairLine d u m ν p q)) := by
  let A := windingEnergy d m p
  let B := windingEnergy d m q
  have pa : 0<A := hm.trans_le (mass_le_energy hm.le d (0,p))
  have pb : 0<B := hm.trans_le (mass_le_energy hm.le d (0,q))
  have decay (x : ℝ) (h : 0<x) : Tendsto (fun β : ℝ => exp (-β*x)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def] using
      tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id (α:=ℝ)).atTop_mul_const h)
  have occ : Tendsto (fun β : ℝ => (1-exp (-β*(A+B)))/((1+exp (-β*A))*(1+exp (-β*B)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (decay _ (add_pos pa pb))).div
      ((tendsto_const_nhds.add (decay A pa)).mul (tendsto_const_nhds.add (decay B pb)))
      (show (1+(0:ℝ))*(1+0)≠0 by norm_num)
  have rational : Continuous (fun z : ℝ => vacuumPairLine d u m z p q) := by
    change Continuous (fun z : ℝ => _ * (2*(A+B)/(z^2+(A+B)^2)))
    have pos := add_pos pa pb
    exact continuous_const.mul (continuous_const.div (by fun_prop) (fun z => (by positivity : 0 < z^2+(A+B)^2).ne'))
  simpa only [one_mul] using occ.mul (rational.continuousAt.tendsto.comp hω)

/-- At fixed volume any sequence of signed carriers approaching ν gives the
printed vacuum form, with both charged endpoint heat factors retained. -/
theorem free_current_zero_temperature {L m κ r ν : ℝ} (hL : 0<L) (hm : 0<m) (hu : 0<κ*r)
    (j : MaxwellMode) (q : ℝ → ℤ) (freq : Tendsto (fun β : ℝ => 2*π/β*(q β:ℝ)) atTop (𝓝 ν)) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let A := fun p => vacuumPairLine d (κ*r) m ν p (j.2.val-p)
    Summable A ∧ 0 < ∑' p,A p ∧
      Tendsto (fun β => ∫ τ in (0:ℝ)..β, carrierPhase β (q β) τ * freeCurrentTime β d m L κ r hd j τ)
        atTop (𝓝 (((2/L^3)*(∑' p,A p):ℝ):ℂ)) := by
  intro d hd A
  let ω (β : ℝ) := 2*π/β*(q β:ℝ)
  let F (β : ℝ) (p : OrderedHopWinding) := thermalPairLine β d (κ*r) m (ω β) p (j.2.val-p)
  have point (p) : Tendsto (fun β => F β p) atTop (𝓝 (A p)) := thermal_limit hm p _ freq
  have dom : ∀ᶠ β : ℝ in atTop, ∀ p, ‖F β p‖ ≤ Graph.heat d (κ*r) p * m⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ p
    have occ := pair_population_bounds hβ hm d (0,p) (0,j.2.val-p)
    have vc := vacuum_cap hm hu.le d (ω β) p (j.2.val-p)
    change ‖pairPopulation β d m (0,p) (0,j.2.val-p) * vacuumPairLine d (κ*r) m (ω β) p (j.2.val-p)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg occ.1.le vc.1.le)]
    exact (mul_le_of_le_one_left vc.1.le occ.2).trans vc.2
  have lim := tendsto_tsum_of_dominated_convergence ((Graph.heat_summable hd hu).mul_right m⁻¹) point dom
  have sum := vacuum_pair_sum hd hu hm ν j.2.val
  refine ⟨sum.1,sum.2,?_⟩
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (lim.const_mul (2/L^3))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  exact (free_current_lattice_formula hβ hL hm hu j (q β)).symm

/-- An explicit signed sampling sequence for every real carrier. -/
theorem sampled_carrier_limit (ν : ℝ) :
    Tendsto (fun β : ℝ => 2*π/β*((⌊β*ν/(2*π)⌋ : ℤ):ℝ)) atTop (𝓝 ν) := by
  have vanish : Tendsto (fun β : ℝ => 2*π/β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (2*π)
  have low : Tendsto (fun β : ℝ => ν-2*π/β) atTop (𝓝 ν) := by
    simpa using (tendsto_const_nhds (x:=ν)).sub vanish
  have bounds : ∀ᶠ β : ℝ in atTop, ν-2*π/β ≤ 2*π/β*((⌊β*ν/(2*π)⌋ : ℤ):ℝ) ∧
      2*π/β*((⌊β*ν/(2*π)⌋ : ℤ):ℝ) ≤ ν := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    let x := β*ν/(2*π)
    let c := 2*π/β
    have pos : 0 < c := div_pos (by positivity) hb
    have eq : c*x = ν := by dsimp [c,x]; field_simp
    have above := mul_le_mul_of_nonneg_left (Int.floor_le x) pos.le
    have below := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) pos
    change ν-c ≤ c*(⌊x⌋:ℝ) ∧ c*(⌊x⌋:ℝ) ≤ ν
    rw [mul_add,mul_one,eq] at below
    exact ⟨by linarith,above.trans_eq eq⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)

end UV.ThermalPair.Smeared.Interaction.Cube
