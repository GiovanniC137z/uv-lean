import UV.MovingProfile

/-! Uniform radial lower bound and a single trial window independent of the switch location. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


theorem lower (D : Switch d u χ) :
    ∃ c : ℝ,0<c ∧ ∀ h : ℝ,0<h → 2*h<d →
    ∀ y∈Icc h 1,c*y^2≤metric u χ h y := by
  obtain ⟨a,ha,h1⟩ := (isCompact_Icc (a:=d) (b:=1)).exists_forall_le'
    D.smooth.continuous.continuousOn (fun y hy => D.outer y ⟨D.radius.trans_le hy.1,hy.2⟩)
  obtain ⟨b,hb,h2⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_forall_le'
    D.smoothSwitch.continuous.continuousOn
    (fun y hy => D.positive y (zero_lt_one.trans_le hy.1))
  let c := min (min a b) 1
  have hc : 0<c := lt_min (lt_min ha hb) zero_lt_one
  refine ⟨c,hc,?_⟩
  intro h hh hd y hy
  by_cases hdy : d≤y
  · rw [same_outer D hh (hd.le.trans hdy)]
    have h : y^2≤1 := by simpa using pow_le_pow_left₀ (hh.trans_le hy.1).le hy.2 2
    exact (mul_le_of_le_one_right hc.le h).trans
      (((min_le_left ..).trans (min_le_left ..)).trans (h1 y ⟨hdy,hy.2⟩))
  rw [metric,D.base y ⟨(hh.trans_le hy.1).le,le_of_not_ge hdy⟩,mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total (2:ℝ) (y/h) with h3|h3
  · rw [D.large _ h3]
    exact min_le_right ..
  exact ((min_le_left ..).trans (min_le_right ..)).trans (h2 _ ⟨(one_le_div hh).mpr hy.1,h3⟩)

theorem fixed_window (D : Switch d u χ) :
    ∃ b : ℝ,0<b ∧ b≤1/2 ∧ ∀ h : ℝ,0<h → 2*h<1/2 →
      ∀ y∈Icc (1-b) 1,1/2≤metric u χ h y ∧ metric u χ h y≤3/2 := by
  have ht : Tendsto u (𝓝 (1:ℝ)) (𝓝 1) := by simpa only [D.boundary] using (D.smooth.continuous.continuousAt (x:=1)).tendsto
  obtain ⟨ε,hε,hw⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<3/2)))
  let b := min (ε/2) (1/2)
  have h1 : b≤1/2 := min_le_right ..
  refine ⟨b,lt_min (by positivity) (by positivity),h1,?_⟩
  intro h hh hh' y hy
  rw [same_outer D hh (by linarith [hy.1])]
  obtain ⟨a,c⟩ := hw (y:=y) (by
    rw [Real.dist_eq,abs_lt]
    have hb : b≤ε/2 := min_le_left ..
    constructor <;> linarith [hy.1,hy.2])
  exact ⟨a.le,c.le⟩

end UV.MovingCollar
