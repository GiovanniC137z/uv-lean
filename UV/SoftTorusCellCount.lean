import UV.EuclideanLatticeGaussianLimit

/-! The soft ball of a translated reciprocal-lattice momentum occupies
uniformly small normalized volume, even for exceptional transfers. -/
noncomputable section
namespace UV.EuclideanLattice
open MeasureTheory Filter Set Real

/-- At mesh d the normalized count of modes in a translated open ball
is at most (2ε+d)ⁿ, uniformly in the translation. The estimate includes
the possible zero lattice momentum. -/
theorem translated_ball_count {n : ℕ} {d ε : ℝ} (hd : 0<d) (hε : 0≤ε) (b : Point n) :
    let weight := fun z : Index n => if ‖gridPoint d z+b‖<ε then d^n else 0
    Summable weight ∧ (∑' z, weight z) ≤ (2*ε+d)^n := by
  classical
  intro weight
  let F := fun p : Point n => if ‖p+b‖<ε then (1:ℝ) else 0
  let S : Set (Point n) := {p | ‖cellPoint d p+b‖<ε}
  have hS : MeasurableSet S := measurableSet_lt ((cell_point_measurable d).add measurable_const).norm measurable_const
  let l := fun i => -b i-ε
  let u := fun i => -b i+ε+d
  let box := univ.pi fun i => Ico (l i) (u i)
  let outer : Set (Point n) := WithLp.ofLp ⁻¹' box
  have hb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have volume_outer : volume outer = ENNReal.ofReal ((2*ε+d)^n) := by
    rw [show volume outer = volume box from (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hb.nullMeasurableSet,
      Real.volume_pi_Ico]
    have diff (i) : u i-l i = 2*ε+d := by dsimp [u,l]; ring
    simp only [diff,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (by positivity : 0≤2*ε+d)]
  have sub : S ⊆ outer := by
    intro p hp
    apply Set.mem_pi.mpr
    intro i _
    have coord := (PiLp.norm_apply_le (cellPoint d p+b) i).trans_lt hp
    change ‖cellPoint d p i+b i‖ < ε at coord
    rw [Real.norm_eq_abs,abs_lt] at coord
    have l₀ := (le_div_iff₀ hd).mp (Int.floor_le (p i/d))
    have u₀ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (p i/d))
    change -ε < d*(⌊p i/d⌋:ℝ)+b i ∧ d*(⌊p i/d⌋:ℝ)+b i < ε at coord
    change -b i-ε ≤ p i ∧ p i < -b i+ε+d
    constructor <;> linarith
  have fin : volume S≠⊤ := ne_top_of_le_ne_top (volume_outer ▸ ENNReal.ofReal_ne_top) (measure_mono sub)
  have step : (fun p => F (cellPoint d p)) = S.indicator (fun _ => (1:ℝ)) := by
    funext p
    by_cases h : p∈S
    · rw [indicator_of_mem h]; exact if_pos h
    · rw [indicator_of_notMem h]; exact if_neg h
  have hi : Integrable (fun p => F (cellPoint d p)) := by
    rw [step,integrable_indicator_iff hS]
    exact integrableOn_const fin
  have series := grid_integral hd F hi
  rw [step,integral_indicator_const 1 hS,smul_eq_mul,mul_one] at series
  have eq (z : Index n) : weight z = d^n*F (gridPoint d z) := by
    dsimp [weight,F]
    split <;> simp
  have hw := series.congr_fun eq
  refine ⟨hw.summable,?_⟩
  rw [hw.tsum_eq]
  have le := measureReal_mono (μ:=volume) sub (volume_outer ▸ ENNReal.ofReal_ne_top)
  simp only [Measure.real,volume_outer,ENNReal.toReal_ofReal (show 0≤(2*ε+d)^n by positivity)] at le
  exact le

end UV.EuclideanLattice
