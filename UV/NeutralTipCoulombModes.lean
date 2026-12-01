import UV.NeutralTipMaxwellLog
import UV.SeamResummedCoulomb

/-! The neutral particle--hole Coulomb square on the spatial torus of a
locked sector plane, with its Gauss zero mode removed. The bound is uniform
over the lifted separation and applies to moving endpoints after a marked hop. -/

noncomputable section
open Real MeasureTheory Set Filter UV.SectorPlane UV.OpticalPairVolume UV.SeamResummed
open scoped RealInnerProductSpace ENNReal Topology
namespace UV.NeutralTipMaxwell

def coulombMode (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) : ℝ :=
  let p := orderedTorusMomentum δ k
  if k = 0 then 0 else exp (-(2*r*‖p‖)) * (1 - cos ⟪p,z⟫) / ‖p‖^2

def coulombEnergy (δ : Fin 3 → ℝ) (V r : ℝ) (z : Spatial) :=
  (∑' k, coulombMode δ r z k) / V

private theorem mode_nonneg (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0 ≤ coulombMode δ r z k := by
  unfold coulombMode
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)

/-- The squared denominator cancels both shell-count powers, leaving an
ordinary geometric series. -/
theorem coulomb_energy_bound {δ : Fin 3 → ℝ} {d V r : ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i)
    (hV : 0 < V) (hr : 0 < r) (z : Spatial) :
    Summable (coulombMode δ r z) ∧ 0 ≤ coulombEnergy δ V r z ∧
      coulombEnergy δ V r z ≤ (26 / (V * d ^ 3)) * r⁻¹ := by
  let t := 2*r*d
  let q := exp (-t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : 0 < q := exp_pos _
  have hlt : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have series : HasSum (fun n : ℕ => q^(n+1)) (q / (1-q)) := by
    simpa [pow_succ, div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_lt_one hq.le hlt).mul_right q
  let B := fun n : ℕ => ENNReal.ofReal (2*q^(n+1)/(d*((n:ℝ)+1))^2)
  let f := fun k => ENNReal.ofReal (coulombMode δ r z k)
  have fzero : f 0 = 0 := by simp [f,coulombMode]
  have radial (n : ℕ) (k : OrderedHopWinding)
      (hk : (n:ℝ)+1 ≤ ‖orderedTorusMomentum (fun _ => 1) k‖) : f k ≤ B n := by
    by_cases hz : k = 0
    · simp [hz, fzero]
    let p := orderedTorusMomentum δ k
    have gap : d * ((n:ℝ)+1) ≤ ‖p‖ :=
      (mul_le_mul_of_nonneg_left hk hd.le).trans (scaled_spacing_le hd hδ k)
    have ep : exp (-(2*r*‖p‖)) ≤ q^(n+1) := by
      rw [show q^(n+1) = exp (((n+1:ℕ):ℝ)*(-t)) from (exp_nat_mul (-t) (n+1)).symm]
      apply exp_le_exp.mpr
      push_cast
      dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 2*r)]
    have amp : 1 - cos ⟪p,z⟫ ≤ 2 := by linarith only [neg_one_le_cos ⟪p,z⟫]
    dsimp only [f,B,coulombMode]
    rw [if_neg hz]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div₀ (by positivity)
      ((mul_le_mul ep amp (sub_nonneg.mpr (cos_le_one _)) (by positivity)).trans_eq (mul_comm _ _))
      (by positivity) (pow_le_pow_left₀ (by positivity) gap 2)
  have cost (n : ℕ) : ENNReal.ofReal (26*((n:ℝ)+1)^2)*B n = ENNReal.ofReal ((52/d^2)*q^(n+1)) := by
    dsimp only [B]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  have envelope := ordered_torus_radial_shell_bound f fzero B radial
  simp_rw [cost] at envelope
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity : 0 ≤ 52/d^2) (pow_nonneg hq.le (n+1)))
    (series.summable.mul_left _), tsum_mul_left, series.tsum_eq] at envelope
  obtain ⟨summable, sum_le⟩ := real_summable_of_envelope (mode_nonneg δ r z)
    (mul_nonneg (by positivity) (div_nonneg hq.le (sub_nonneg.mpr hlt.le))) envelope
  refine ⟨summable, div_nonneg (tsum_nonneg (mode_nonneg δ r z)) hV.le, ?_⟩
  have geom : q/(1-q) ≤ 1/t := by
    apply (div_le_div_iff₀ (sub_pos.mpr hlt) ht).mpr
    dsimp [q]
    rw [exp_neg]
    field_simp
    linarith only [add_one_le_exp t]
  calc coulombEnergy δ V r z ≤ (52/d^2)*(q/(1-q))/V := div_le_div_of_nonneg_right sum_le hV.le
       _ ≤ (52/d^2)*(1/t)/V := by gcongr
       _ = _ := by dsimp [t]; field_simp; ring

theorem measurable_coulomb_energy (δ : Fin 3 → ℝ) (V : ℝ) :
    Measurable (fun y : ℝ × Spatial => coulombEnergy δ V y.1 y.2) := by
  unfold coulombEnergy
  apply Measurable.div_const
  have h (k : OrderedHopWinding) : Measurable (fun y : ℝ × Spatial => coulombMode δ y.1 y.2 k) := by
    unfold coulombMode
    split <;> fun_prop
  have sum_m := (Measurable.ennreal_tsum (fun k => (h k).ennreal_ofReal)).ennreal_toReal
  convert sum_m using 1
  funext y
  let f := coulombMode δ y.1 y.2
  have hn := mode_nonneg δ y.1 y.2
  change (∑' k, f k) = (∑' k, ENNReal.ofReal (f k)).toReal
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (hn k)).symm

/-- Include only the charged time interval after creation. The separation
may depend on the radial and charged paths and on the hop time. -/
def coulombAfter {T : ℝ} (δ : Fin 3 → ℝ) (V s : ℝ)
    (r : RadialHistory T) (z : ℝ → Spatial) :=
  ∫ t in (0:ℝ)..T, if s < t then coulombEnergy δ V (r.val t) (z t) else 0

theorem coulomb_after_eq_interval {T s : ℝ} (hs : s ∈ Icc 0 T) (δ : Fin 3 → ℝ) (V : ℝ)
    (r : RadialHistory T) (z : ℝ → Spatial) :
    coulombAfter δ V s r z = ∫ t in s..T, coulombEnergy δ V (r.val t) (z t) := by
  rw [coulombAfter, intervalIntegral.integral_of_le (hs.1.trans hs.2),
    intervalIntegral.integral_of_le hs.2]
  change (∫ t in Ioc 0 T, (Ioi s).indicator (fun t => coulombEnergy δ V (r.val t) (z t)) t) = _
  rw [setIntegral_indicator measurableSet_Ioi]
  have inter : Ioc (0:ℝ) T ∩ Ioi s = Ioc s T := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [inter]

theorem measurable_coulomb_after {T V : ℝ} (hT : 0 ≤ T) (δ : Fin 3 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (s : Ω → ℝ) (r : Ω → RadialHistory T)
    (z : Ω × ℝ → Spatial) (ms : Measurable s) (mr : Measurable r) (mz : Measurable z) :
    Measurable (fun x => coulombAfter δ V (s x) (r x) (fun t => z (x,t))) := by
  let f := fun p : Ω × ℝ => if s p.1 < p.2 then coulombEnergy δ V ((r p.1).val p.2) (z p) else 0
  have ce : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have ev : Measurable (fun p : Ω × ℝ => (r p.1).val p.2) := ce.measurable.comp ((mr.comp measurable_fst).prodMk (measurable_snd (α := Ω) (β := ℝ)))
  have energy : Measurable (fun p : Ω × ℝ => coulombEnergy δ V ((r p.1).val p.2) (z p)) :=
    (measurable_coulomb_energy δ V).comp (f := fun p : Ω × ℝ => ((r p.1).val p.2,z p)) (ev.prodMk mz)
  have cond : MeasurableSet {p : Ω × ℝ | s p.1 < p.2} :=
    measurableSet_lt (ms.comp measurable_fst) measurable_snd
  have mf : Measurable f := Measurable.ite cond energy measurable_const
  simp only [coulombAfter, intervalIntegral.integral_of_le hT]
  exact (mf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).measurable

/-- On every positive continuous radial history, the actual Gauss square is
nonnegative and dominated by the same clock used by the neutral ground law. -/
theorem coulomb_after_clock {T V d : ℝ} {δ : Fin 3 → ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    (hδ : ∀ i, d ≤ δ i) (hV : 0 < V) (s : ℝ) (r : RadialHistory T)
    (z : ℝ → Spatial) (mz : Measurable z) :
    0 ≤ coulombAfter δ V s r z ∧ coulombAfter δ V s r z ≤ coulombClock (26/(V*d^3)) r := by
  let P := fun t => if s < t then coulombEnergy δ V (r.val t) (z t) else 0
  let C := 26 / (V * d^3)
  have pos : 0 ≤ C := by dsimp [C]; positivity
  have energy : Measurable (fun t : ℝ => coulombEnergy δ V (r.val t) (z t)) :=
    (measurable_coulomb_energy δ V).comp (f := fun t : ℝ => (r.val t,z t)) (r.val.continuous.measurable.prodMk mz)
  have cond : MeasurableSet {t : ℝ | s < t} := measurableSet_Ioi
  have mP : Measurable P := Measurable.ite cond energy measurable_const
  have pw (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ P t ∧ P t ≤ C*(1+(r.val t)⁻¹) := by
    obtain ⟨_, n, b⟩ := coulomb_energy_bound hd hδ hV (r.property t ht) (z t)
    dsimp only [P]
    split
    · exact ⟨n, b.trans (mul_le_mul_of_nonneg_left (by linarith) pos)⟩
    · exact ⟨le_rfl, mul_nonneg pos (by have := r.property t ht; positivity)⟩
  have bound : IntervalIntegrable (fun t => C*(1+(r.val t)⁻¹)) volume 0 T :=
    (continuousOn_const.mul (continuousOn_const.add (r.val.continuous.continuousOn.inv₀
      (fun t ht => (r.property t ht).ne')))).intervalIntegrable_of_Icc hT
  have hP : IntervalIntegrable P volume 0 T := by
    apply bound.mono_fun' mP.aestronglyMeasurable
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := pw t ⟨ht.1.le,ht.2⟩
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  exact ⟨intervalIntegral.integral_nonneg hT (fun t ht => (pw t ht).1),
    intervalIntegral.integral_mono_on hT hP bound (fun t ht => (pw t ht).2)⟩

end UV.NeutralTipMaxwell
