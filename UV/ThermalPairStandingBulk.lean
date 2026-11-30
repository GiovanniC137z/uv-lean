import UV.EuclideanLatticeGaussianLimit
import UV.ThermalPairStandingVacuum

/-! Joint removal of the two free thermal box regulators for the full
projected current, at fixed positive mass and endpoint smearing. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real MeasureTheory Filter UV.SectorPlane UV.EuclideanLattice
open scoped Topology

/-- Two physical smeared ends at the actual spatial momenta p and k−p. -/
def continuumPairLine (u m ν : ℝ) (k p : Spatial) : ℝ :=
  let q := k-p
  let D := UV.FurtherOptical.energy m p + UV.FurtherOptical.energy m q
  (UV.FurtherOptical.attenuation u p * UV.FurtherOptical.attenuation u q)^2 * (2*D/(ν^2+D^2))

private def bulkPopulation (β m : ℝ) (p q : Spatial) :=
  let A := UV.FurtherOptical.energy m p
  let B := UV.FurtherOptical.energy m q
  (1-exp (-β*(A+B)))/((1+exp (-β*A))*(1+exp (-β*B)))

private theorem energy_floor {m : ℝ} (hm : 0<m) (p : Spatial) : m ≤ UV.FurtherOptical.energy m p := by
  rw [UV.FurtherOptical.energy,Real.le_sqrt hm.le (by positivity)]
  linarith only [sq_nonneg ‖p‖]

private theorem population_bounds {β m : ℝ} (hβ : 0<β) (hm : 0<m) (p q : Spatial) :
    0 < bulkPopulation β m p q ∧ bulkPopulation β m p q ≤ 1 := by
  let A := UV.FurtherOptical.energy m p
  let B := UV.FurtherOptical.energy m q
  have gap := add_pos (UV.FurtherOptical.energy_pos hm p) (UV.FurtherOptical.energy_pos hm q)
  change 0 < (1-exp (-β*(A+B)))/_ ∧ _ ≤ 1
  have z : 1 ≤ (1+exp (-β*A))*(1+exp (-β*B)) := one_le_mul_of_one_le_of_one_le
    (by linarith only [exp_pos (-β*A)]) (by linarith only [exp_pos (-β*B)])
  exact ⟨div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) gap))) (by positivity),
    (div_le_one (by positivity)).mpr ((sub_le_self 1 (exp_pos _).le).trans z)⟩

private theorem continuous_bulk_line {m : ℝ} (hm : 0<m) (u : ℝ) :
    Continuous (fun z : ℝ × Spatial × Spatial => continuumPairLine u m z.1 z.2.1 z.2.2) := by
  unfold continuumPairLine UV.FurtherOptical.attenuation
  apply Continuous.mul
  · fun_prop
  apply Continuous.div
  · unfold UV.FurtherOptical.energy
    fun_prop
  · unfold UV.FurtherOptical.energy
    fun_prop
  · intro z
    have h := add_pos (UV.FurtherOptical.energy_pos hm z.2.2) (UV.FurtherOptical.energy_pos hm (z.2.1-z.2.2))
    positivity

private theorem bulk_line_cap {m u : ℝ} (hm : 0<m) (hu : 0≤u) (ν : ℝ) (k p : Spatial) :
    0 < continuumPairLine u m ν k p ∧ continuumPairLine u m ν k p ≤
      m⁻¹ * exp (-(u*‖p‖^2)) := by
  let q := k-p
  let D := UV.FurtherOptical.energy m p + UV.FurtherOptical.energy m q
  have hD : 2*m ≤ D := by dsimp [D]; linarith only [energy_floor hm p,energy_floor hm q]
  have prop := pair_propagator_cap hm hD ν
  have h (x : Spatial) : 0<UV.FurtherOptical.attenuation u x ∧ UV.FurtherOptical.attenuation u x≤1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _))⟩
  let w := UV.FurtherOptical.attenuation u p * UV.FurtherOptical.attenuation u q
  have pos : 0<w := mul_pos (h p).1 (h q).1
  have wp : w ≤ UV.FurtherOptical.attenuation u p := mul_le_of_le_one_right (h p).1.le (h q).2
  have ws : w^2 ≤ UV.FurtherOptical.attenuation u p := by
    rw [pow_two]
    exact (mul_le_of_le_one_right pos.le (wp.trans (h p).2)).trans wp
  change 0 < w^2*(2*D/(ν^2+D^2)) ∧ _ ≤ _
  have cap := mul_le_mul ws prop.2 prop.1.le (h p).1.le
  exact ⟨mul_pos (sq_pos_of_pos pos) prop.1,by simpa only [UV.FurtherOptical.attenuation,neg_mul,mul_comm] using cap⟩

set_option maxHeartbeats 650000 in
private theorem population_limit {β : ℕ→ℝ} (hβ : ∀ j, 0<β j) (cold : Tendsto β atTop atTop)
    {m : ℝ} (hm : 0<m) (p q : ℕ→Spatial) :
    Tendsto (fun j => bulkPopulation (β j) m (p j) (q j)) atTop (𝓝 1) := by
  let A := fun j => UV.FurtherOptical.energy m (p j)
  let B := fun j => UV.FurtherOptical.energy m (q j)
  have decay (E : ℕ→ℝ) (hE : ∀ j, m≤E j) : Tendsto (fun j => exp (-β j * E j)) atTop (𝓝 0) := by
    have top := tendsto_atTop_mono (fun j => mul_le_mul_of_nonneg_left (hE j) (hβ j).le) (cold.atTop_mul_const hm)
    simpa only [neg_mul,Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp top
  have a := decay A (fun j => energy_floor hm _)
  have b := decay B (fun j => energy_floor hm _)
  have ab := decay (fun j => A j+B j) (fun j => (energy_floor hm _).trans
    (le_add_of_nonneg_right (UV.FurtherOptical.energy_pos hm (q j)).le))
  change Tendsto (fun j => (1-exp (-β j*(A j+B j)))/((1+exp (-β j*A j))*(1+exp (-β j*B j)))) atTop (𝓝 1)
  simpa only [sub_zero,add_zero,one_mul,div_one] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ab).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add a).mul ((tendsto_const_nhds (x:=(1:ℝ))).add b))
      (show (1+(0:ℝ))*(1+0) ≠ 0 by norm_num)

private theorem momentum_difference (d : ℝ) (k p : OrderedHopWinding) :
    gridPoint d (k-p) = gridPoint d k - gridPoint d p := by
  ext i
  change d*((k i-p i:ℤ):ℝ) = d*(k i:ℝ)-d*(p i:ℝ)
  push_cast
  ring

private theorem lattice_thermal_line (β d u m ν : ℝ) (k p : OrderedHopWinding) :
    thermalPairLine β d u m ν p (k-p) =
      bulkPopulation β m (gridPoint d p) (gridPoint d k-gridPoint d p) *
        continuumPairLine u m ν (gridPoint d k) (gridPoint d p) := by
  rw [←momentum_difference]
  unfold continuumPairLine
  rw [←momentum_difference]
  rfl

/-- Along any growing cubic boxes and cooling Gibbs states, with arbitrary
convergent signed carrier and spatial readouts, the exact connected
free standing-current trace converges to the continuum momentum integral.
The comparison is joint in the two regulators. -/
theorem free_current_joint_limit {m κ r ν : ℝ} (hm : 0<m) (hu : 0<κ*r) (k : Spatial)
    (L β : ℕ→ℝ) (hL : ∀ i,0<L i) (hβ : ∀ i,0<β i) (large : Tendsto L atTop atTop)
    (cold : Tendsto β atTop atTop) (j : ℕ→MaxwellMode) (q : ℕ→ℤ)
    (space : Tendsto (fun i => gridPoint (2*π/L i) (j i).2.val) atTop (𝓝 k))
    (freq : Tendsto (fun i => 2*π/β i*(q i:ℝ)) atTop (𝓝 ν)) :
    let d := fun i => 2*π/L i
    let hd := fun i => div_pos (show (0:ℝ)<2*π by positivity) (hL i)
    Tendsto (fun i => ∫ τ in (0:ℝ)..β i, CARTrace.carrierPhase (β i) (q i) τ *
      freeCurrentTime (β i) (d i) m (L i) κ r (hd i) (j i) τ) atTop
      (𝓝 (((2/(2*π)^3)*(∫ p : Spatial, continuumPairLine (κ*r) m ν k p):ℝ):ℂ)) := by
  intro d hd
  let K := fun i => gridPoint (d i) (j i).2.val
  let ω := fun i => 2*π/β i*(q i:ℝ)
  let F := fun i p => bulkPopulation (β i) m p (K i-p) * continuumPairLine (κ*r) m (ω i) (K i) p
  have mesh : Tendsto d atTop (𝓝 0) := by
    simpa only [d,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul (2*π)
  have meas (i) : Measurable (F i) := by
    dsimp [F,bulkPopulation,continuumPairLine,UV.FurtherOptical.energy,UV.FurtherOptical.attenuation]
    fun_prop
  have bound (i p) : |F i p|≤ m⁻¹*exp (-((κ*r)*‖p‖^2)) := by
    have pop := population_bounds (hβ i) hm p (K i-p)
    have line := bulk_line_cap hm hu.le (ω i) (K i) p
    rw [abs_of_nonneg (mul_nonneg pop.1.le line.1.le)]
    exact (mul_le_of_le_one_left line.1.le pop.2).trans line.2
  have point (p : Spatial) : Tendsto (fun i => F i (cellPoint (d i) p)) atTop (𝓝 (continuumPairLine (κ*r) m ν k p)) := by
    have sp := cell_point_tendsto d hd mesh p
    have line := (continuous_bulk_line hm (κ*r)).continuousAt.tendsto.comp (freq.prodMk_nhds (space.prodMk_nhds sp))
    have occ := population_limit hβ cold hm (fun i => cellPoint (d i) p) (fun i => K i-cellPoint (d i) p)
    simpa only [one_mul] using occ.mul line
  have sum := gaussian_grid_limit hu (inv_nonneg.mpr hm.le) d hd mesh F _ meas bound point
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (sum.const_mul (2/(2*π)^3))).congr
  intro i
  rw [free_current_lattice_formula (hβ i) (hL i) hm hu (j i) (q i)]
  apply congrArg Complex.ofReal
  have C : (2/(2*π)^3)*(d i)^3 = 2/(L i)^3 := by dsimp [d]; field_simp
  have row (p : OrderedHopWinding) : F i (gridPoint (d i) p) = thermalPairLine (β i) (d i) (κ*r) m (ω i) p ((j i).2.val-p) :=
    (lattice_thermal_line ..).symm
  change (2/(2*π)^3)*((d i)^3*∑' p,F i (gridPoint (d i) p)) = _
  rw [←mul_assoc,C]
  exact congrArg _ (tsum_congr row)

/-- Every continuum transfer, even zero, can be approached by permitted
nonzero standing modes. The same construction works in either polarization. -/
theorem sample_spatial_mode (d : ℕ→ℝ) (hd : ∀ j, 0<d j) (mesh : Tendsto d atTop (𝓝 0))
    (k : Spatial) (s : Fin 2) :
    ∃ j : ℕ→MaxwellMode, (∀ i, (j i).1=s) ∧
      Tendsto (fun i => gridPoint (d i) (j i).2.val) atTop (𝓝 k) := by
  let w : OrderedHopWinding := fun i => if i=0 then 1 else 0
  have hw : w≠0 := by
    intro e
    have h := congrFun e 0
    norm_num [w] at h
  let v : Spatial := EuclideanSpace.single 0 1
  have lattice (t : ℝ) : gridPoint t w = t • v := by
    ext i
    by_cases h : i=0 <;> simp [gridPoint,w,v,EuclideanSpace.single_apply,h]
  by_cases hz : k=0
  · subst k
    refine ⟨fun _ => (s,⟨w,hw⟩),fun _ => rfl,?_⟩
    simp only [lattice]
    simpa only [zero_smul] using mesh.smul_const v
  · let choose (i : ℕ) : NonzeroWave := if h : gridIndex (d i) k≠0 then ⟨_,h⟩ else ⟨w,hw⟩
    refine ⟨fun i => (s,choose i),fun _ => rfl,?_⟩
    have lim := cell_point_tendsto d hd mesh k
    apply lim.congr'
    filter_upwards [lim.eventually_ne hz] with i good
    have h : gridIndex (d i) k≠0 := by
      intro z
      apply good
      change gridPoint (d i) (gridIndex (d i) k) = 0
      rw [z]
      ext h
      simp [gridPoint]
    simp [choose,h,cellPoint]

/-- The continuum integral itself is positive and absolutely finite for
every real frequency and transfer at positive mass and smearing. -/
theorem bulk_current_integrable_positive {m u : ℝ} (hm : 0<m) (hu : 0<u) (ν : ℝ) (k : Spatial) :
    Integrable (continuumPairLine u m ν k) ∧ 0 < ∫ p,continuumPairLine u m ν k p := by
  let f := continuumPairLine u m ν k
  have g := UV.integrable_real_degree_gaussian (μ := (MeasureTheory.volume : Measure Spatial)) (a:=u) (D:=0) hu le_rfl
  have major : Integrable (fun p : Spatial => m⁻¹*exp (-(u*‖p‖^2))) := by
    have h : Integrable (fun p : Spatial => exp (-(u*‖p‖^2))) := by
      simpa only [Real.rpow_zero,one_add_one_eq_two,mul_assoc,inv_mul_cancel_left₀ (by norm_num : (2:ℝ)≠0)] using g.const_mul (2:ℝ)⁻¹
    exact h.const_mul _
  have meas : Measurable f := by
    unfold f continuumPairLine UV.FurtherOptical.energy UV.FurtherOptical.attenuation
    fun_prop
  have fi := major.mono' meas.aestronglyMeasurable (ae_of_all _ fun p => by
    have h := bulk_line_cap hm hu.le ν k p
    exact (Real.norm_of_nonneg h.1.le).le.trans h.2)
  refine ⟨fi,(integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p => (bulk_line_cap hm hu.le ν k p).1.le) fi).mpr ?_⟩
  have sup : Function.support f = Set.univ := Set.eq_univ_of_forall fun p => (bulk_line_cap hm hu.le ν k p).1.ne'
  change 0 < MeasureTheory.volume (Function.support f)
  rw [sup]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

end UV.ThermalPair.Smeared.Interaction.Cube
