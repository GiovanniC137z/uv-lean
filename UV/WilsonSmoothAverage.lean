import UV.WilsonSmoothWick

/-! Commuting the complete charged path sum with the shared preparation
and both Gaussian copies. The contraction of each fixed path is given
by the labelled Wick sum, with every Fourier direction retained. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

variable {b : ℕ} (t : Boundary b) (L : Law)

def Series.amplitude (P : Series) (i : P.idx) := Poly.wick t L (P.route i)

def Series.sample (P : Series) (i : P.idx) (a : Joint) :=
  (test t a:ℂ)*P.term L.Z i a.1

/-- Absolute convergence includes the simultaneous collection of every
charged slot, including all open initial slots. The integrated absolute
mass bound is on the genuine sample products before Wick reduction. -/
theorem Series.average {P : Series} {F : PreparedSample→ℂ} (s : Series.sound L P F) :
    Summable (fun i => ∫ a, ‖P.sample t L i a‖ ∂L.μ.prod L.ν) ∧
    Summable (fun i => ‖P.amplitude t L i‖) ∧
    HasSum (P.amplitude t L) (∫ a : Joint,(test t a:ℂ)*F a.1 ∂L.μ.prod L.ν) := by
  obtain ⟨reg,B,hB,h⟩ := s
  let μ := L.μ.prod L.ν
  let f := P.sample t L
  let cap := fun a : Joint => ‖(test t a:ℂ)‖ * B a.1
  have testmem : MemLp (fun a => (test t a:ℂ)) 2 μ := (test_two t L).ofReal
  have bmem : MemLp (fun a : Joint => B a.1) 2 μ :=
    (show MemLp B 2 L.μ by simpa using hB 2).comp_measurePreserving (measurePreserving_fst)
  have major : Integrable cap μ := testmem.norm.integrable_mul bmem
  have aeh := (measurePreserving_fst (μ:=L.μ) (ν:=L.ν)).quasiMeasurePreserving.ae h
  have ia (i) : Integrable (f i) μ := by
    apply major.mono' (testmem.aestronglyMeasurable.mul
      ((Poly.measurable (reg i) L.hZ).comp measurable_fst).aestronglyMeasurable)
    filter_upwards [aeh] with a ha
    change ‖(test t a:ℂ)*P.term L.Z i a.1‖ ≤ cap a
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((ha.1.le_tsum i (fun _ _ => norm_nonneg _)).trans ha.2.1)
      (norm_nonneg _)
  have am : Summable (fun i => ∫ a,‖f i a‖ ∂μ) := by
    apply summable_of_sum_le (c:=∫ a,cap a ∂μ) (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro S
    rw [←integral_finset_sum S (fun i _ => (ia i).norm)]
    apply integral_mono_ae (integrable_finset_sum _ (fun i _ => (ia i).norm)) major
    filter_upwards [aeh] with a ha
    simp only [f,sample,norm_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left ((ha.1.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans ha.2.1)
      (norm_nonneg _)
  have eq (i) : (∫ a,f i a ∂μ)=P.amplitude t L i := Poly.pairing t L _ (reg i) (ia i)
  refine ⟨am,am.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_),?_⟩
  · rw [←eq i]
    exact norm_integral_le_integral_norm _
  · have val : (∫ a,∑' i,f i a ∂μ)=∫ a : Joint,(test t a:ℂ)*F a.1 ∂μ := by
      apply integral_congr_ae
      filter_upwards [aeh] with a ha
      exact (ha.2.2.mul_left (test t a:ℂ)).tsum_eq
    rw [←val,show P.amplitude t L=(fun i => ∫ a,f i a ∂μ) from (funext eq).symm]
    exact hasSum_integral_of_summable_integral_norm ia am

variable {J : Type} [Fintype J] [DecidableEq J]
variable {m w : ℝ} (hm : 0<m) (hw : 0≤w)

def bareSum (m w : ℝ) (u v : J→ChargedSpace) (p : ℕ) :=
  ∑' i, (graphs m w u v p).amplitude t L i

abbrev empty := (fun i : Empty => i.elim : Empty → ChargedSpace)
abbrev noTests : Boundary 0 := Fin.elim0

def vacuumSum (m w : ℝ) (p : ℕ) :=
  (bareSum noTests L m w empty empty p).re

theorem bare_average (u v : J→ChargedSpace) (p : ℕ) :
    let P := graphs m w u v p
    Summable (fun i => ∫ a, ‖P.sample t L i a‖ ∂L.μ.prod L.ν) ∧
    Summable (fun i => ‖P.amplitude t L i‖) ∧
    bareSum t L m w u v p =
      ∫ a : Joint,(test t a:ℂ)*preparedProbeOrder hm hw L.hZ u v p a.1 ∂L.μ.prod L.ν := by
  have out := Series.average t L (graphs_sound L hm hw u v p)
  exact ⟨out.1,out.2.1,out.2.2.tsum_eq⟩

theorem vacuum_average (p : ℕ) :
    vacuumSum L m w p=(∫ y,preparedProbeOrder hm hw L.hZ empty empty p y ∂L.μ).re := by
  rw [vacuumSum,(bare_average noTests L hm hw empty empty p).2.2]
  have r (a : Joint) : test noTests a=1 := by simp [test,testedBoundaryWord]
  simp only [r,Complex.ofReal_one,one_mul,integral_fun_fst,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

end UV.WilsonCharge.Bare
