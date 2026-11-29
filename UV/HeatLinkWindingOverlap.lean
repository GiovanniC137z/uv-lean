import UV.HeatLinkLiftPair
import UV.HeatLinkPhotonSampling
import UV.ContinueNormalLatticeLoops

/-! Uniform exponentially small contribution of distinct period lifts.
Here the chosen four-vector basis spans the position period lattice. -/

noncomputable section
open Real MeasureTheory MeasureTheory.Measure
namespace UV.HeatLinkMarks

def pairOverlap (σ : ℝ) (w : OSFourSpace) : ℝ :=
  ∫ z : OSFourSpace, liftSize σ (z-(1/2:ℝ) • w)*liftSize σ (z+(1/2:ℝ) • w)

theorem pairOverlap_nonneg {σ : ℝ} (hσ : 0<σ) (w : OSFourSpace) : 0≤pairOverlap σ w := by
  have hn (z : OSFourSpace) : 0≤liftSize σ z := div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)
  exact integral_nonneg fun _ => mul_nonneg (hn _) (hn _)

theorem overlap_at_zero {σ : ℝ} (hσ : 0<σ) : pairOverlap σ 0=liftDiagonal σ := by
  simpa [pairOverlap,pow_two] using (diagonal_lift hσ).2

def windingRatio (σ : ℝ) (w : OSFourSpace) := if w=0 then 0 else
  (1+‖w‖^2/(16*σ^2))*exp (-‖w‖^2/(8*σ^2))

theorem winding_ratio_sum (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 →
      let f := fun w : NormalReciprocalLattice b => windingRatio σ w
      Summable f ∧ (∑' w, f w) ≤ C*exp (-c/σ^2) := by
  obtain ⟨ρ,hρ,hgap⟩ := normal_lattice_mode_gap b
  let c := ρ^2/32
  let a := ρ/32
  have hc : 0<c := by dsimp [c]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨C,hC,H⟩ := normal_lattice_exponential_shifts b ha
  have hb := H 0
  simp only [add_zero] at hb
  let g := fun w : NormalReciprocalLattice b => exp (-a*‖(w:OSFourSpace)‖)
  have hm : Measurable (fun x : OSFourSpace => exp (-a*‖x‖)) := by fun_prop
  have hI : Integrable g count := (integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hb.1
  have hmass : (∫ w, g w ∂count) ≤ C := (integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable).symm.trans_le hb.2
  have hg : Summable g := by
    simpa only [Real.norm_of_nonneg (exp_pos _).le,g] using integrable_count_iff.mp hI
  have hval := integral_countable' hI
  simp only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul] at hval
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ h₁ f
  have hpos (w : NormalReciprocalLattice b) : 0≤f w := by dsimp [f,windingRatio]; split <;> positivity
  have hpt (w : NormalReciprocalLattice b) : f w ≤ exp (-c/σ^2)*g w := by
    by_cases hz : w=0
    · subst w; simp [f,windingRatio,g]; positivity
    have hne : (w:OSFourSpace)≠0 := fun h => hz (Subtype.ext h)
    let n := ‖(w:OSFourSpace)‖
    have hn := hgap w hz
    have hs₂ : σ^2≤1 := by nlinarith [sq_nonneg (1-σ),mul_nonneg (sub_nonneg.mpr h₁) hσ.le]
    have hterm : c/σ^2+a*n ≤ n^2/(16*σ^2) := by
      dsimp [c,a]; field_simp
      nlinarith [pow_le_pow_left₀ hρ.le hn 2,
        mul_le_mul_of_nonneg_right hn (norm_nonneg (w:OSFourSpace)),
        mul_le_of_le_one_right (mul_nonneg hρ.le (norm_nonneg (w:OSFourSpace))) hs₂]
    change (if (w:OSFourSpace)=0 then 0 else (1+n^2/(16*σ^2))*exp (-n^2/(8*σ^2))) ≤
      exp (-c/σ^2)*exp (-a*n)
    rw [if_neg hne,←exp_add]
    calc
      _ ≤ exp (n^2/(16*σ^2))*exp (-n^2/(8*σ^2)) := mul_le_mul_of_nonneg_right
        ((add_comm 1 _).le.trans (Real.add_one_le_exp _)) (exp_pos _).le
      _ ≤ _ := by
        rw [←exp_add]; apply exp_le_exp.mpr
        linarith only [hterm,show n^2/(16*σ^2)+ -n^2/(8*σ^2) = -(n^2/(16*σ^2)) by ring,
          show -c/σ^2 + -a*n = -(c/σ^2+a*n) by ring]
  have hs := hg.mul_left (exp (-c/σ^2))
  have hf := hs.of_nonneg_of_le hpos hpt
  refine ⟨hf,(hf.tsum_le_tsum hpt hs).trans ?_⟩
  rw [tsum_mul_left,←hval,mul_comm C]
  exact mul_le_mul_of_nonneg_left hmass (exp_pos _).le

theorem total_distinct_lifts (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 →
    let f := fun w : NormalReciprocalLattice b => if w=0 then 0 else pairOverlap σ w
    Summable f ∧ (∑' w, f w) ≤ liftDiagonal σ*C*exp (-c/σ^2) := by
  obtain ⟨C,c,hC,hc,H⟩ := winding_ratio_sum b
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ h₁ f
  have hD : 0≤liftDiagonal σ := by dsimp [liftDiagonal]; positivity
  have hpos (w : NormalReciprocalLattice b) : 0≤f w := by dsimp [f]; split <;> simp [pairOverlap_nonneg hσ]
  have hpt (w : NormalReciprocalLattice b) : f w ≤ liftDiagonal σ*windingRatio σ w := by
    by_cases hz : w=0
    · simp [f,hz,windingRatio]
    · have hne : (w:OSFourSpace)≠0 := fun h => hz (Subtype.ext h)
      simp only [f,hz,if_false,windingRatio,hne]
      exact (distinct_lift_bound hσ (w:OSFourSpace)).2.trans_eq (by ring)
  obtain ⟨hs,hb⟩ := H σ hσ h₁
  have hsum := hs.mul_left (liftDiagonal σ)
  have hf := hsum.of_nonneg_of_le hpos hpt
  refine ⟨hf,(hf.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hD

end UV.HeatLinkMarks
