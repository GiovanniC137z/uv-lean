import UV.CTFinishModes
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Joint integration of the actual mixed determinant derivatives in
finite mode families. All external transverse soft factors may be pulled
out together, even when one or more external momenta vanish. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {Q P ι κ : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]

theorem ct_loop_bounds {H : RootedHopping ι} {m : ℝ} (hm : 0 < m) {r : Q → ℝ}
    (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1) {f} (hf : CTCombination (ctLoop H m r) f) :
    Measurable (fun z : Q × RootMomentum => f z.1 z.2) ∧
    ∃ M : ℝ, ∀ s, Integrable (f s) ∧ (∫ x, ‖f s x‖) ≤ M := by
  induction hf with
  | zero => exact ⟨measurable_const,0,fun s => by simp⟩
  | atom w =>
    obtain ⟨B,_,h⟩ := w.uniform H hm
    exact ⟨w.measurable H hm hr,B,fun s => h (r s) (hI s) s⟩
  | @add f g _ _ ha hb =>
    obtain ⟨hma,A,hf⟩ := ha
    obtain ⟨hmb,B,hg⟩ := hb
    refine ⟨hma.add hmb,A+B,fun s => ⟨(hf s).1.add (hg s).1,?_⟩⟩
    apply (integral_mono ((hf s).1.add (hg s).1).norm
      ((hf s).1.norm.add (hg s).1.norm) (fun x => norm_add_le _ _)).trans
    simp only [Pi.add_apply]
    rw [integral_add (hf s).1.norm (hg s).1.norm]
    exact add_le_add (hf s).2 (hg s).2
  | @scale f u hu K hK _ ih =>
    obtain ⟨hmf,A,hf⟩ := ih
    refine ⟨(hu.comp measurable_fst).smul hmf,K*A,fun s => ⟨(hf s).1.const_mul (u s),?_⟩⟩
    simp only [smul_eq_mul,norm_mul,integral_const_mul]
    exact mul_le_mul (hK s) (hf s).2 (integral_nonneg fun _ => norm_nonneg _)
      ((norm_nonneg _).trans (hK s))

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

/-- Photon tree and chord factors multiplied by the mixed derivatives of
the actual determinant ratios. Each charged component has its own
independent carrier and spatial momentum and its own hopping strength. -/
theorem ct_determinant_graph_absolute
    {H : RootedHopping ι} {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, |r i s| ≤ 1) (U : ∀ i, CTModeSource H m (r i) P κ) (us : C → List P) :
    Integrable (UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
        (fun i => (U i).density (us i)))
      ((μ.prod (Measure.pi fun _ : B.Chord => volume)).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))) := by
  have hp := rooted_photon_product B line c hv ha b
  have h (i) := ct_loop_bounds hm (hr i) (hI i) ((U i).expansion (us i))
  choose M hM using fun i => (h i).2
  exact (UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    (μ.prod (Measure.pi fun _ : B.Chord => volume)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ)
    (fun i => (h i).1) (fun i s => (hM i s).1)
    M (fun i s => (hM i s).2)).1

/-- An entry carries either an external transverse momentum or no
external soft factor (e.g. an internal mark already charged to a line). -/
def ctSoft : Option OSFourSpace → ℝ
  | none => 1
  | some k => min 1 ‖k‖

theorem ctJet_rescale (f : P → ℂ) (us : List (Option OSFourSpace × P)) (x : P) :
    ctJet (us.map fun u => ctSoft u.1 • u.2) f x =
      (us.map fun u => ctSoft u.1).prod • ctJet (us.map Prod.snd) f x := by
  induction us generalizing x with
  | nil => simp [ctJet]
  | cons u us ih =>
    let c := ctSoft u.1
    let g := fun t : ℝ => ctJet (us.map Prod.snd) f (x + t • u.2)
    have hc : deriv (fun t : ℝ => ctJet (us.map Prod.snd) f (x + t • (c • u.2))) 0 =
        c • deriv g 0 := by
      simpa only [g,zero_mul,smul_smul,mul_comm c] using deriv_comp_mul_left c g 0
    simp only [List.map_cons,List.prod_cons,ctJet,ih,← Pi.smul_def,deriv_const_smul']
    dsimp only [c] at hc
    rw [hc,smul_smul,mul_comm]

omit [Nonempty ι] in
theorem ct_determinant_soft_factors {H : RootedHopping ι} {m : ℝ} {r : C → Q → ℝ}
    (U : ∀ i, CTModeSource H m (r i) P κ) (us : C → List (Option OSFourSpace × P))
    (w : Q → ℂ) (z : Q × (C → RootMomentum)) :
    UV.wilsonJointFactors w
      (fun i => (U i).density ((us i).map fun u => ctSoft u.1 • u.2)) z =
    (∏ i, ((((us i).map fun u => ctSoft u.1).prod : ℝ) : ℂ)) *
      UV.wilsonJointFactors w (fun i => (U i).density ((us i).map Prod.snd)) z := by
  simp only [UV.wilsonJointFactors,CTModeSource.density,ctJet_rescale,Complex.real_smul,prod_mul_distrib]
  ring

end UV.SectorPlane
