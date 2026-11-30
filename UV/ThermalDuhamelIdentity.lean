import UV.ThermalDuhamelSmoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Duhamel's identity between two spectral heat semigroups. Comparing
matrix elements in the two actual bases avoids a derivative of an
unbounded generator in operator norm. -/
noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set MeasureTheory Filter
open scoped ComplexInnerProductSpace

/-- Scalar integrand obtained from a pair of actual energies. This identity
holds at coincident energies and never divides by a spectral gap. -/
theorem mixed_heat_energy_integral (E F t : ℝ) :
    (∫ s in (0:ℝ)..t, (E-F)*exp (-(t-s)*E)*exp (-s*F)) =
      exp (-t*F)-exp (-t*E) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => exp (-(t-s)*E-s*F))
      ((E-F)*exp (-(t-s)*E)*exp (-s*F)) s := by
    have hx := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.mul_const E).sub
      ((hasDerivAt_id s).mul_const F)
    convert hx.exp using 1
    rw [mul_assoc,←exp_add]
    dsimp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s : ℝ => (E-F)*exp (-(t-s)*E)*exp (-s*F)) by fun_prop).intervalIntegrable _ _)]
  simp

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the heat-regularized insertion is Bochner integrable, the finite
difference of the two bounded heat operators is the signed Duhamel
integral. The two heat operators may have different eigenbases. -/
theorem duhamel_two_bases (b : HilbertBasis ι ℂ H) (a : HilbertBasis κ ℂ H)
    (E : ι → ℝ) (F : κ → ℝ) {t : ℝ} (ht : 0<t)
    (h₁ h₀ Q : ℝ → H →L[ℂ] H) (W : κ → H)
    (left : ∀ s, 0≤s → ∀ i v, ⟪b i,h₁ s v⟫=(exp (-s*E i):ℂ)*⟪b i,v⟫)
    (right : ∀ s, 0≤s → ∀ j, h₀ s (a j)=(exp (-s*F j):ℂ) • a j)
    (reg : ∀ s, 0<s → ∀ j, Q s (a j)=(exp (-s*F j):ℂ) • W j)
    (entry : ∀ i j, ⟪b i,W j⟫=((E i-F j:ℝ):ℂ)*⟪b i,a j⟫)
    (hi : IntervalIntegrable (fun s => (h₁ (t-s)).comp (Q s)) volume 0 t) :
    h₀ t - h₁ t = ∫ s in (0:ℝ)..t, (h₁ (t-s)).comp (Q s) := by
  let T := ∫ s in (0:ℝ)..t, (h₁ (t-s)).comp (Q s)
  have eval (i j) : ⟪b i,T (a j)⟫ = ⟪b i,(h₀ t-h₁ t) (a j)⟫ := by
    let L := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (a j))
    change L T=_
    rw [show T=∫ s in (0:ℝ)..t, (h₁ (t-s)).comp (Q s) by rfl,←L.intervalIntegral_comp_comm hi]
    calc
      _ = ∫ s in (0:ℝ)..t,
          (((E i-F j)*exp (-(t-s)*E i)*exp (-s*F j):ℝ):ℂ)*⟪b i,a j⟫ := by
        apply intervalIntegral.integral_congr_ae'
        · apply ae_of_all
          intro s hs
          change ⟪b i,h₁ (t-s) (Q s (a j))⟫=_
          rw [left _ (sub_nonneg.mpr hs.2),reg _ hs.1,inner_smul_right,entry]
          push_cast
          ring
        · exact Ioc_eq_empty (not_lt.mpr ht.le) ▸ ae_of_all _ (fun _ hs => False.elim hs)

      _ = ((exp (-t*F j)-exp (-t*E i):ℝ):ℂ)*⟪b i,a j⟫ := by
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,mixed_heat_energy_integral]
      _ = _ := by rw [ContinuousLinearMap.sub_apply,inner_sub_right,right _ ht.le,inner_smul_right,left _ ht.le,Complex.ofReal_sub,sub_mul]
  have v (j) : (h₀ t - h₁ t) (a j) = T (a j) := by
    apply b.repr.injective
    ext i
    simpa only [HilbertBasis.repr_apply_apply] using (eval i j).symm
  ext x
  have q := a.hasSum_repr x
  have q₁ := ((h₀ t-h₁ t).hasSum q)
  have q₂ := T.hasSum q
  simp only [map_smul,v] at q₁
  exact q₁.unique (by simpa only [map_smul] using q₂)

end UV.ThermalPair.Duhamel
