import UV.CTRootedParameters

/-! Integrate each normalized hopping derivative before sewing the
photon graph. This keeps an actual mixed logarithmic coefficient as
the charged-loop integrand and gives a bound uniform in every shift. -/

noncomputable section
open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology

namespace UV.SectorPlane

variable {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]

theorem ct_parameter_integral (μ : Measure X) [SigmaFinite μ]
    (F : Q × ℝ → X → ℂ)
    (hm : Measurable (fun z : (Q × ℝ) × X => F z.1 z.2)) {B : ℝ}
    (hu : ∀ z, Integrable (F z) μ ∧ (∫ x, ‖F z x‖ ∂μ) ≤ B) :
    Measurable (fun z : Q × X => ∫ t in Icc (0:ℝ) 1, F (z.1,t) z.2) ∧
    ∃ M : ℝ, ∀ q, Integrable (fun x => ∫ t in Icc (0:ℝ) 1, F (q,t) x) μ ∧
      (∫ x, ‖∫ t in Icc (0:ℝ) 1, F (q,t) x‖ ∂μ) ≤ M := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  have h' : Measurable (fun z : (Q × X) × ℝ => F (z.1.1,z.2) z.1.2) :=
    hm.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  refine ⟨(h'.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,∫ _t, B ∂ν,fun q => ?_⟩
  let G := fun z : X × ℝ => F (q,z.2) z.1
  have hg : Measurable G := hm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hi : Integrable (fun t => ∫ x, ‖G (x,t)‖ ∂μ) ν := by
    refine (integrable_const B).mono' (hg.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable ?_
    apply ae_of_all
    intro t
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hu (q,t)).2
  have hj : Integrable G (μ.prod ν) :=
    (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun t => (hu (q,t)).1),hi⟩
  refine ⟨hj.integral_prod_left,?_⟩
  apply (integral_mono hj.integral_prod_left.norm hj.integral_norm_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans
  rw [← integral_prod _ hj.norm,integral_prod_symm _ hj.norm]
  exact integral_mono hi (integrable_const _) (fun t => (hu (q,t)).2)

def ctInterpolation (q : Q × ℝ) : ℝ := max 0 (min 1 q.2)

omit [MeasurableSpace Q] in
theorem ct_interpolation_range (q : Q × ℝ) : ctInterpolation q ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

omit [MeasurableSpace Q] in
theorem ct_interpolation_abs (q : Q × ℝ) : |ctInterpolation q| ≤ 1 := by
  rw [abs_of_nonneg (ct_interpolation_range q).1]
  exact (ct_interpolation_range q).2

theorem ct_interpolation_measurable : Measurable (ctInterpolation (Q := Q)) :=
  measurable_const.max (measurable_const.min measurable_snd)

variable {P ι K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

namespace CTAction

variable {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)

def torusCoefficient (us : List P) (k : K) (s : Q) (x : GradedChargedLoop) :=
  ∫ t in Icc (0:ℝ) 1, A.rootDensity M.mass us k s (M.chargedPoint x) t

theorem torus_prepared (us : List P) (k : K) :
    ∀ᶠ S : Finset K in atTop, k ∈ S ∧ ∀ hk : k ∈ S, ∀ s x,
      ctJet us (A.basedLog M.mass S s (M.chargedPoint x) ⟨k,hk⟩) 0 =
        A.torusCoefficient us k s x := by
  filter_upwards [eventually_ge_atTop (A.reach M.mass us k)] with S hs
  have h : A.reach M.mass us k ⊆ S := hs
  have hk : k ∈ A.reach M.mass us k :=
    (A.source M.mass (r := fun _ => 0) measurable_const (by simp)).mem_needed _ _
  exact ⟨h hk,fun hk s x => A.based_jet M.mass_pos us S ⟨k,hk⟩ h s (M.chargedPoint x)⟩

theorem torus_bounds [Nonempty ι] (us : List P) (k : K) :
    Measurable (fun z : Q × GradedChargedLoop => A.torusCoefficient us k z.1 z.2) ∧
    ∃ B : ℝ, ∀ s, Integrable (A.torusCoefficient us k s) gradedChargedMeasure ∧
      (∫ x, ‖A.torusCoefficient us k s x‖ ∂gradedChargedMeasure) ≤ B := by
  let U := A.pulled M.mass (R := Q × ℝ) measurable_fst ct_interpolation_measurable ct_interpolation_abs
  let F := fun z x => U.density us k z (M.chargedPoint x)
  have hb := ct_torus_loop_bounds M ct_interpolation_measurable ct_interpolation_abs (U.expansion us k)
  obtain ⟨B,hB⟩ := hb.2
  have he (s : Q) (x : GradedChargedLoop) :
      A.torusCoefficient us k s x = ∫ t in Icc (0:ℝ) 1, F (s,t) x := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    have h : ctInterpolation (s,t) = t := by
      simp only [ctInterpolation,min_eq_right ht.2,max_eq_right ht.1]
    dsimp only [F,U,CTShift.density]
    rw [rootDensity,dif_pos ht,CTShift.density,A.pulled_route]
    apply congrArg Matrix.trace
    apply A.route_congr
    exact h.symm
  have hf : A.torusCoefficient us k = fun s x => ∫ t in Icc (0:ℝ) 1, F (s,t) x :=
    funext fun s => funext (he s)
  rw [hf]
  exact ct_parameter_integral gradedChargedMeasure F hb.1 hB

end CTAction
end UV.SectorPlane
