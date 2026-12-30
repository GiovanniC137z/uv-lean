import UV.MovingDivergence
import UV.MovingThreshold
import UV.MovingExample

/-! A single counterexample with the fixed slope four. The same masses, metrics and lowest modes work for all finite tori and all lapses. -/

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

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


/-- The shell estimates and both conclusions refer to the same
profiles and laws. In particular for 1/2 ≤ α < 3/2 every member has all
inverse powers, but the free mass of the entire preparation is infinite. -/
theorem fixed_slope_example (hq : 0<q) :
    ∃ N : ℕ,∃ w : ℕ → ℝ → ℝ,
      let t := fun n => radius (n+N)
      let f := fun n => metric outside cut (t n)
      Summable t ∧
      (∀ n,0<t n ∧ deriv (f n) 1=4 ∧ GroundLaw (f n) q (w n)) ∧
      ∀ (B : NormalReciprocalBasis) (m κ α : ℝ),0<m → 0<κ → 0<α →
        (∀ n,(IntegrableOn (tested B m κ α 0 (w n)) (Ioc 0 1) ↔ 2*α<3) ∧
          (2*α<3 → ∀ P : ℝ,0≤P → IntegrableOn (tested B m κ α P (w n)) (Ioc 0 1))) ∧
        (1/2≤α → (∑' n,contribution B m κ α (t n) (f n) (w n)) = ∞) := by
  obtain ⟨C,hc,H⟩ := uniform_family example_switch hq
  have hs := shrink.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((shrink.eventually H).and hs)
  have hd (n : ℕ) : 0<radius (n+N) ∧ 2*radius (n+N)<1/2 := by
    obtain ⟨h1,h2⟩ := (hN (n+N) (by omega)).2
    exact ⟨h1,by linarith⟩
  choose p hp using fun n => (hN (n+N) (by omega)).1
  refine ⟨N,p,?_,?_,?_⟩
  · exact (summable_nat_add_iff N).mpr reference_finite
  · exact fun n => ⟨(hd n).1,fixed_slope (hd n).1 (by linarith [(hd n).2]),(hp n).1⟩
  intro B m κ α hm hk ha
  exact ⟨fun n => threshold example_switch (hd n).1 (hd n).2 (hp n).1 B hm hk ha,
    fun ha' => blow_up (shrink.comp (tendsto_add_atTop_nat N)) hc hp hm hk ha' B⟩

end UV.MovingCollar
