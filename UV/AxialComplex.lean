import UV.AxialMinimum

/-! Real and imaginary parts contribute independently to the energy of a complex Fourier coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

def mode (b : ℝ) (w : ℝ → ℂ) :=
  action b (fun z => (w z).re)+action b (fun z => (w z).im)

def radial (b : ℝ) (w : ℝ → ℂ) :=
  original b (fun z => (w z).re)+original b (fun z => (w z).im)

def extendsData (b : ℝ) (g : ℂ) (w : ℝ → ℂ) :=
  w 0=g ∧ Admitted b (fun z => (w z).re) ∧ Admitted b (fun z => (w z).im)

def solution (b : ℝ) (g : ℂ) (z : ℝ) := (exp (-b*z):ℂ)*g

theorem mode_in_depth (a : ℝ) (j : ℤ) (w : ℝ → ℂ) :
    radial |(j:ℝ)-a| (w ∘ collarDepth) = mode |(j:ℝ)-a| w ∧
      (w ∘ collarDepth) 1 = w 0 := by
  refine ⟨?_,by simp [collarDepth]⟩
  exact congrArg₂ (· + ·) (coordinate _ (fun z => (w z).re))
    (coordinate _ (fun z => (w z).im))

theorem energy_pair (hb : 0≤b) (g : ℂ) :
    ENNReal.ofReal (b*‖g‖^2) = ENNReal.ofReal (b*g.re^2) + ENNReal.ofReal (b*g.im^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq,mul_add,ENNReal.ofReal_add
    (by positivity) (by positivity)]

theorem mode_lower {g : ℂ} {w : ℝ → ℂ} (h : extendsData b g w) (hb : 0≤b) :
    ENNReal.ofReal (b*‖g‖^2) ≤ mode b w := by
  rw [energy_pair hb,←h.1]
  exact add_le_add (minimum h.2.1 hb) (minimum h.2.2 hb)

theorem solve (hb : 0≤b) (g : ℂ) :
    extendsData b g (solution b g) ∧ mode b (solution b g)=ENNReal.ofReal (b*‖g‖^2) := by
  have hre : (fun z => (solution b g z).re) = harmonic b g.re := by
    funext z
    rw [solution,harmonic]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_comm _ _
  have him : (fun z => (solution b g z).im) = harmonic b g.im := by
    funext z
    rw [solution,harmonic]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_comm _ _
  rw [extendsData,mode,hre,him,action_harmonic hb,action_harmonic hb,energy_pair hb]
  exact ⟨⟨by simp [solution],(harmonic_attains hb _).1,(harmonic_attains hb _).1⟩,rfl⟩

end UV.HolonomyBoundary
