import UV.TemporalResidues

/-! The true off-axis simple residue of the shifted contact-minus-bubble trace. Degenerate Hamiltonian levels are retained in each projection. -/

noncomputable section
open Complex Filter Matrix Set
open scoped Topology Matrix
namespace UV.TemporalResidues
variable {d : ℕ} {S : Type*} {ν : ℝ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ


open private temporalScaledInv temporalScaledInv_continuousAt temporalScaledInv_eq
  temporalScaledInv_zero from UV.ContinuationChargeResidue

def shifted (e : Fin d → ℝ) (C Q : Mat) (ν : ℝ) (z : ℂ) : ℂ :=
  let R := temporalDiagonalResolvent e
  (R z * C).trace - (R z * Qᴴ * R (z+I*ν)*Q).trace

def shiftedResidue (e : Fin d → ℝ) (Q : Mat) (ν E : ℝ) : ℂ :=
  ∑ b ∈ levels e,weight e Q E b/((b:ℂ)-E-I*ν)

theorem shifted_ne (hn : ν≠0) (a b : ℝ) : (b:ℂ)-a-I*ν≠0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hn this

theorem residue (e : Fin d → ℝ) (C Q : Mat) (hn : ν≠0) (E : ℝ) :
    Tendsto (fun t : ℂ => t*shifted e C Q ν (t-(E:ℂ)-I*ν))
      (𝓝[≠] (0:ℂ)) (𝓝 (-shiftedResidue e Q ν E)) := by
  let P := temporalEnergyProjection e E
  let D := fun t => diagonal (fun i => temporalScaledInv E (e i) t)
  let A := fun t => temporalDiagonalResolvent e (t-(E:ℂ)-I*ν)
  let F := fun t => (t • (A t*C)).trace-(A t * Qᴴ * D t * Q).trace
  have hD : ContinuousAt D 0 := by
    exact (continuous_id.matrix_diagonal.continuousAt).comp
      (continuousAt_pi.mpr (fun i => temporalScaledInv_continuousAt E (e i)))
  have hA : ContinuousAt A 0 := by
    apply (continuous_id.matrix_diagonal.continuousAt).comp
    apply continuousAt_pi.mpr
    intro i
    apply ContinuousAt.inv₀ (by fun_prop)
    rw [show (0:ℂ)-E-I*ν+e i = e i-(E:ℂ)-I*ν by ring]
    exact shifted_ne hn _ _
  have htr : Continuous (Matrix.trace : Mat → ℂ) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  have hF : ContinuousAt F 0 :=
    (htr.continuousAt.comp (continuousAt_id.smul (hA.mul continuousAt_const))).sub
      (htr.continuousAt.comp (((hA.mul continuousAt_const).mul hD).mul continuousAt_const))
  have hD₀ : D 0 = P := by
    unfold D P temporalEnergyProjection
    simp only [temporalScaledInv_zero]
  have hF₀ : F 0 = -shiftedResidue e Q ν E := by
    simp only [F,zero_mul,zero_sub,hD₀,shiftedResidue,A,resolution,P,Finset.sum_mul,
      Matrix.smul_mul,trace_sum,trace_smul,block,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [show -(E:ℂ)-I*ν+b = b-(E:ℂ)-I*ν by ring,div_eq_mul_inv,mul_comm]
  rw [←hF₀]
  apply hF.continuousWithinAt.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hDt : D t = t • temporalDiagonalResolvent e (t-(E:ℂ)) := by
    unfold D temporalDiagonalResolvent
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    exact temporalScaledInv_eq E (e i) t ht
  simp [F,hDt,shifted,A,mul_sub]

end UV.TemporalResidues
