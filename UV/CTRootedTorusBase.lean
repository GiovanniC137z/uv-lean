import UV.CTRootedGraph
import UV.ContinueTwoBandGradedGraph

/-! Fixed-torus evaluation of a rooted charged circulation. The same
Hamiltonian, direction vectors and source are used before and after
sampling the three-momentum on the physical torus lattice. -/

noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]

def GradedMatterModel.rooted (M : GradedMatterModel ι) : RootedHopping ι :=
  ⟨M.carrier,M.grading,M.symbol,M.fixed,M.hopping⟩

def GradedMatterModel.chargedPoint (M : GradedMatterModel ι) (x : GradedChargedLoop) : RootMomentum :=
  (x.1,M.momentum x.2)

theorem GradedMatterModel.measurable_chargedPoint (M : GradedMatterModel ι) :
    Measurable M.chargedPoint :=
  measurable_fst.prodMk ((measurable_of_countable M.momentum).comp measurable_snd)

theorem RootWilsonRoute.torus (w : RootWilsonRoute Q) (M : GradedMatterModel ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s,
      Integrable (fun k => ‖w.value M.symbol s (M.momentum k)‖) count ∧
        (∫ k, ‖w.value M.symbol s (M.momentum k)‖ ∂count) ≤ B := by
  obtain ⟨B,hB,h⟩ := graded_wilson_lattice_bounds
    (M.spacing_pos 0) (M.spacing_pos 1) (M.spacing_pos 2) M.symbol w.order
  refine ⟨B,hB,fun s => ?_⟩
  obtain ⟨_,hs,hb⟩ := h w.direction (w.base s) (fun i => w.photon i s)
  have hi : Integrable (fun k => ‖w.value M.symbol s (M.momentum k)‖) count := by
    rw [integrable_count_iff]
    simpa only [norm_norm] using hs
  refine ⟨hi,?_⟩
  rw [integral_countable' hi]
  simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul] using hb

theorem ct_torus_integrate (M : GradedMatterModel ι) (w : RootWilsonRoute Q) (s : Q) {B : ℝ}
    (hi : Integrable (fun k => ‖w.value M.symbol s (M.momentum k)‖) count)
    (hb : (∫ k, ‖w.value M.symbol s (M.momentum k)‖ ∂count) ≤ B)
    {A : ℝ} (hA : 0≤A) (b c : ℝ) (F : RootMomentum → ℂ) (hF : Measurable F)
    (h : ∀ x : RootMomentum, ‖F x‖ ≤ A*(twoBandFrequencyBound M.mass (x.1+b)*
      twoBandFrequencyBound M.mass (x.1+c)*‖w.value M.symbol s x.2‖)) :
    Integrable (fun x => F (M.chargedPoint x)) gradedChargedMeasure ∧
      (∫ x, ‖F (M.chargedPoint x)‖ ∂gradedChargedMeasure) ≤ A*(Real.pi/M.mass)*B := by
  let f := fun t => twoBandFrequencyBound M.mass (t+b)*twoBandFrequencyBound M.mass (t+c)
  let g := fun k => ‖w.value M.symbol s (M.momentum k)‖
  have hf := twoBand_frequency_product M.mass_pos b c
  have hfg := (hf.1.mul_prod hi).const_mul A
  have ii : Integrable (fun x => F (M.chargedPoint x)) gradedChargedMeasure :=
    hfg.mono' (hF.comp M.measurable_chargedPoint).aestronglyMeasurable
      (ae_of_all _ (fun x => h (M.chargedPoint x)))
  refine ⟨ii,(integral_mono ii.norm hfg (fun x => h (M.chargedPoint x))).trans ?_⟩
  rw [gradedChargedMeasure,integral_const_mul,integral_prod_mul f g,mul_assoc A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hf.2 hb (integral_nonneg fun _ => norm_nonneg _)
    (div_nonneg Real.pi_pos.le M.mass_pos.le)) hA

end UV.SectorPlane
