import UV.ZeroCollarSine

/-! Extend the Dirichlet trial by zero as an element of the radial Hilbert space. The derivative is only needed on each open cell. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {a b : ℝ}

def crop (a b : ℝ) (f : ℝ → ℝ) := (Ioc a b).indicator f

theorem crop_integral (ha : 0≤a) (hab : a<b) (hb : b≤1) (f : ℝ → ℝ) :
    (∫ r in (0:ℝ)..1,crop a b f r)=∫ r in a..b,f r := by
  rw [crop,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hab.le,
    setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc ha hb)]

theorem crop_integrable (hab : a<b) {f : ℝ → ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (crop a b f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp h)).integrableOn

theorem local_mem (a b : ℝ) (k : ℕ) :
    MemLp (crop a b (sine a b k)) 2 radialMeasure := by
  have h := sine_cont a b k
  have hm : MemLp (sine a b k) 2 radialMeasure :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      ((h.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact hm.indicator measurableSet_Ioc

def localMode (a b : ℝ) (k : ℕ) : RealRadialL2 := (local_mem a b k).toLp _

theorem local_rep (a b : ℝ) (k : ℕ) :
    ∀ᵐ r ∂radialMeasure,localMode a b k r=crop a b (sine a b k) r :=
  (local_mem a b k).coeFn_toLp

theorem local_inner (ha : 0≤a) (hab : a<b) (hb : b≤1) (j k : ℕ) :
    ⟪localMode a b j,localMode a b k⟫_ℝ=if j=k then 1 else 0 := by
  rw [←radial_inner (local_rep a b j) (local_rep a b k)]
  have he : (fun r => crop a b (sine a b j) r*crop a b (sine a b k) r)=
      crop a b (fun r => sine a b j r*sine a b k r) := by
    ext r
    by_cases h : r∈Ioc a b <;> simp [crop,h]
  rw [he,crop_integral ha hab hb]
  split
  · subst k
    simpa only [sq] using (sine_norm hab j).1
  exact sine_orthogonal hab (by assumption)

theorem local_disjoint {c d : ℝ} (h : b≤c ∨ d≤a) (j k : ℕ) :
    ⟪localMode a b j,localMode c d k⟫_ℝ=0 := by
  rw [←radial_inner (local_rep a b j) (local_rep c d k)]
  have he (r : ℝ) : crop a b (sine a b j) r*crop c d (sine c d k) r=0 := by
    by_cases h₁ : r∈Ioc a b
    · have h₂ : r∉Ioc c d := by
        rintro ⟨hl,hr⟩
        exact h.elim (fun x => (not_lt.mpr (h₁.2.trans x)) hl)
          (fun x => (not_lt.mpr (hr.trans x)) h₁.1)
      simp [crop,h₂]
    simp [crop,h₁]
  simp only [he,intervalIntegral.integral_zero]

end UV.QuarticTrace