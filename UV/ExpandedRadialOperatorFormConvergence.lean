import UV.ExpandedRadialOperatorForm

/-! Strong L² convergence plus convergence of the form energies implies
convergence in the form graph norm when the limit is in the operator
domain. The cross term is derived from the representation identity. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace UV.ExpandedRadialOperator

theorem formDerivative_tendsto_of_energy {ι : Type*} {l : Filter ι}
    {c : ℝ} (hc : 0 < c) (v : ι → (radialFormDerivative hc).domain)
    (u : (complexRadialOperator hc).domain)
    (hL : Tendsto (fun i => (v i : ComplexRadialL2)) l (𝓝 (u : ComplexRadialL2)))
    (hE : Tendsto (fun i => (radialForm hc (v i) (v i)).re) l
      (𝓝 (radialForm hc (radialOperator_formVector hc u) (radialOperator_formVector hc u)).re)) :
    Tendsto (fun i => radialFormDerivative hc (v i)) l
      (𝓝 (radialFormDerivative hc (radialOperator_formVector hc u))) := by
  let U := radialOperator_formVector hc u
  have hC : Continuous (fun w : ComplexRadialL2 => (⟪complexRadialOperator hc u, w⟫_ℂ).re) := by
    fun_prop
  have hcross := hC.continuousAt.tendsto.comp hL
  have heq : (⟪complexRadialOperator hc u, (u : ComplexRadialL2)⟫_ℂ).re =
      (radialForm hc U U).re :=
    congrArg Complex.re (radialForm_represents_operator hc u U).symm
  have hsq (i : ι) : ‖radialFormDerivative hc (v i) - radialFormDerivative hc U‖^2 =
      (radialForm hc (v i) (v i)).re -
        2*(⟪complexRadialOperator hc u, (v i : ComplexRadialL2)⟫_ℂ).re +
          (radialForm hc U U).re := by
    rw [norm_sub_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (radialFormDerivative hc (v i)),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (radialFormDerivative hc U),
      inner_re_symm (𝕜 := ℂ) (radialFormDerivative hc (v i)) (radialFormDerivative hc U)]
    change (radialForm hc (v i) (v i)).re - 2*(radialForm hc U (v i)).re +
      (radialForm hc U U).re = _
    rw [radialForm_represents_operator hc u (v i)]
  have hnorm : Tendsto (fun i => ‖radialFormDerivative hc (v i) - radialFormDerivative hc U‖^2)
      l (𝓝 (0 : ℝ)) := by
    have h := (hE.sub (hcross.const_mul 2)).add
      (tendsto_const_nhds (x := (radialForm hc U U).re))
    convert h using 1
    · exact funext hsq
    · congr 1
      rw [heq]
      ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end UV.ExpandedRadialOperator
