import UV.MovingEnvelope

/-! Uniform control of values and second derivatives in the three regions from the fixed envelopes. -/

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


theorem uniform (D : Switch d u χ) (hm : 0<M) (hb : envelope u M) (hs : envelope (shape χ) M)
    (hh : 0<h) (hd : 2*h<d) :
    (∀ y∈Ioc (0:ℝ) 1,metric u χ h y≤M ∧ |deriv (deriv (metric u χ h)) y|≤M) ∧
    (∀ y∈Ioo (0:ℝ) (2*h), metric u χ h y≤M*h^2) := by
  have hk {y} (hy : y∈Ioc (0:ℝ) (2*h)) :
      metric u χ h y≤M*h^2 ∧ |deriv (deriv (metric u χ h)) y|≤M := by
    have hy' : y∈Ioo (0:ℝ) d := ⟨hy.1,hy.2.trans_lt hd⟩
    rw [inner_shape D hh (Ioo_subset_Icc_self hy'),zoom_acceleration D hh hy']
    obtain ⟨a,b⟩ := hs (y/h) ⟨(div_pos hy.1 hh).le,(div_le_iff₀ hh).mpr hy.2⟩
    rw [mul_comm M]
    exact ⟨mul_le_mul_of_nonneg_left a (sq_nonneg _),b⟩
  refine ⟨?_,fun y hy => (hk ⟨hy.1,hy.2.le⟩).1⟩
  intro y hy
  rcases le_or_gt y (2*h) with h1|h1
  · have h2 : h^2≤1 := by nlinarith [D.compact]
    obtain ⟨h3,h4⟩ := hk ⟨hy.1,h1⟩
    exact ⟨h3.trans (mul_le_of_le_one_right hm.le h2),h4⟩
  have hlo : metric u χ h =ᶠ[𝓝 y] u := by
    filter_upwards [Ioi_mem_nhds h1] with z hz using same_outer D hh (le_of_lt hz)
  rw [hlo.deriv.deriv_eq,hlo.eq_of_nhds]
  exact hb y ⟨hy.1.le,by linarith [hy.2]⟩

end UV.MovingCollar
