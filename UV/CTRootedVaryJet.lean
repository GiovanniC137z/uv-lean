import UV.CTRootedUniform

/-! Directional multilinearity is local. It applies on the open
invertible locus, with no smoothness requirement across a singular
determinant. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

open Filter
open scoped Topology

private theorem ct_vary_direction (f : P → ℂ) (x v : P) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h : DifferentiableAt ℝ f (x+(0:ℝ) • v) := by simpa using hf
  simpa only [Function.comp_def,zero_smul,add_zero] using h.hasFDerivAt.comp_hasDerivAt 0 hl

theorem ctJet_smooth_on (f : P → ℂ) (S : Set P) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (l : List P) : ContDiffOn ℝ ∞ (ctJet l f) S := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    apply ((ih.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).congr
    intro x hx
    exact (ct_vary_direction _ _ _ ((ih.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))).deriv

theorem ctJet_slot_linear (f : P → ℂ) (S : Set P) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (x : P) (hx : x ∈ S) (l h : List P) (u v : P) (a b : ℝ) :
    ctJet (l ++ (a • u + b • v)::h) f x =
      a • ctJet (l ++ u::h) f x + b • ctJet (l ++ v::h) f x := by
  have hd (vs : List P) (x : P) (hx : x ∈ S) : DifferentiableAt ℝ (ctJet vs f) x :=
    ((ctJet_smooth_on f S hS hf vs).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have he (vs : List P) (w : P) (x : P) (hx : x ∈ S) :
      HasDerivAt (fun t : ℝ => ctJet vs f (x+t • w)) (ctJet (w::vs) f x) 0 := by
    have h' := ct_vary_direction _ _ w (hd vs x hx)
    rw [ctJet,h'.deriv]
    exact h'
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append,ctJet,(ct_vary_direction _ _ _ (hd h x hx)).deriv,map_add,map_smul]
  | cons w l ih =>
    have h₁ := he (l ++ u::h) w x hx
    have h₂ := he (l ++ v::h) w x hx
    have h3 := (h₁.const_smul a).add (h₂.const_smul b)
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, x+t • w ∈ S :=
      (show Continuous (fun t : ℝ => x+t • w) by fun_prop).continuousAt
        (hS.mem_nhds (by simpa using hx : x+(0:ℝ) • w ∈ S))
    exact (h3.congr_of_eventuallyEq (f₁ := fun t : ℝ => ctJet (l ++ (a • u + b • v)::h) f (x+t • w))
      (h4.mono fun t ht => ih _ ht)).deriv

end UV.SectorPlane
