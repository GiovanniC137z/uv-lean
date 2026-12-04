import UV.HeatLinkSourceContact
import UV.HeatLinkSourceOrders
import UV.MarkedFourierExhaustion

/-! Electromagnetic coefficients before the Fourier cutoffs are removed.
The factorial is the Taylor factorial of the single Wilson exponential.
Polarization, external momentum, and source multiplicity are retained. -/
noncomputable section
open Finset Polynomial MeasureTheory Real UV.SectorPlane
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

variable {I : Type*} [Fintype I]

/-- The literal exponential evaluated at one displacement. The finite
complex Fourier expansion also covers the two real Fourier quadratures. -/
def planeWilson (u : I→UnitVector OSFourSpace) (p : I→OSFourSpace) (a : I→ℂ)
    (x z : OSFourSpace) (e : ℝ) :=
  Complex.exp ((e:ℂ)* ∑ i, a i*chordLeg (u i) (p i) x z)

theorem exponential_jet (c : ℂ) (n : ℕ) (e : ℝ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp ((t:ℂ)*c)) e =
      c^n*Complex.exp ((e:ℂ)*c) := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show (iteratedDeriv n (fun t : ℝ => Complex.exp ((t:ℂ)*c)))=
      (fun x : ℝ => c^n*Complex.exp ((x:ℂ)*c)) from funext ih]
    have lin : HasDerivAt (fun t : ℝ => (t:ℂ)*c) c e := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt e (hasDerivAt_id e)).mul_const c
    have d := lin.cexp.const_mul (c^n)
    rw [d.deriv]
    ring


theorem planeWilson_marks (u : I→UnitVector OSFourSpace) (p : I→OSFourSpace) (a : I→ℂ)
    (x z : OSFourSpace) (n : ℕ) :
    iteratedDeriv n (planeWilson u p a x z) 0 =
    ∑ s : Fin n→I, (∏ j,a (s j))*(∏ j,chordLeg (u (s j)) (p (s j)) x z) := by
  classical
  unfold planeWilson
  rw [exponential_jet]
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,←Finset.prod_mul_distrib]
  calc
    _ = ∏ _ : Fin n, ∑ i,a i * chordLeg (u i) (p i) x z := by simp
    _ = _ := Fintype.prod_sum _

private theorem assigned_integrable {σ : ℝ} (hσ : 0<σ) {n : ℕ}
    (u : Fin n→UnitVector OSFourSpace) (p : Fin n→OSFourSpace) (k x : OSFourSpace) :
    Integrable (fun z => (phase k (x+z)*∏ j,chordLeg (u j) (p j) x z) • spinKernel σ z) := by
  have leg (i) : Measurable (chordLeg (u i) (p i) x) := by
    unfold chordLeg
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have h : Continuous (fun v : OSFourSpace×ℝ => phase (p i) (x+v.2 • v.1)) := by unfold phase; fun_prop
    apply Measurable.mul (by fun_prop) (h.measurable.stronglyMeasurable.integral_prod_right').measurable
  have spin : Measurable (spinKernel σ) := by
    unfold spinKernel density wilsonHeatWindow diracSlash
    apply Measurable.smul (by fun_prop)
    exact Finset.measurable_sum _ fun j _ => (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj j).continuous.measurable).smul_const _
  have wave : Measurable (fun z : OSFourSpace => phase k (x+z)) := by unfold phase; fun_prop
  refine (spin_moment hσ n).mono' ((wave.mul (Finset.measurable_prod _ fun i _ => leg i)).smul spin).aestronglyMeasurable ?_
  apply ae_of_all
  intro z
  rw [norm_smul,norm_mul,phase_norm,one_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin n, ‖z‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
        (f:=fun t : ℝ => phase (p i) (x+t • z)) (C:=(1:ℝ)) (fun t _ => (phase_norm _ _).le)
      simp only [sub_zero,abs_one,mul_one] at h
      simp only [chordLeg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) h).trans ((abs_real_inner_le_norm z (u i).val).trans_eq (by rw [(u i).property,mul_one]))
    _ = _ := by simp

/-- Every coefficient of the spin-weighted displacement operator at a finite
Fourier background is the sum over the original labelled contact placements. -/
theorem source_hop_order {σ : ℝ} (hσ : 0<σ) (u : I→UnitVector OSFourSpace) (p : I→OSFourSpace)
    (a : I→ℂ) (k x : OSFourSpace) (n : ℕ) :
    (∫ z, (phase k (x+z)*iteratedDeriv n (planeWilson u p a x z) 0) • spinKernel σ z) =
      ∑ s : Fin n→I, let out := k+∑ j,p (s j)
        ((∏ j,a (s j))*phase out x) • contactAverage (twoBandPathFractions n) σ (u ∘ s)
          (chordShift 0 (fun j => -p (s j))) out := by
  classical
  simp_rw [planeWilson_marks,Finset.mul_sum,Finset.sum_smul]
  let W := fun (s : Fin n→I) z => (phase k (x+z)*∏ j,chordLeg (u (s j)) (p (s j)) x z) • spinKernel σ z
  have eq (s : Fin n→I) (z : OSFourSpace) :
      (phase k (x+z)*((∏ j,a (s j))*(∏ j,chordLeg (u (s j)) (p (s j)) x z))) • spinKernel σ z =
      (∏ j,a (s j)) • W s z := by
    dsimp only [W]
    rw [smul_smul]
    congr 1
    ring
  simp_rw [eq]
  have hi (s : Fin n→I) : Integrable (fun z => (∏ j,a (s j)) • W s z) :=
    by simpa only [Pi.smul_apply,Function.comp_apply,W] using
      (assigned_integrable hσ (u ∘ s) (p ∘ s) k x).smul (∏ j,a (s j))
  rw [integral_finset_sum _ fun s _ => hi s]
  apply sum_congr rfl
  intro s _
  rw [integral_smul]
  dsimp only [W]
  have hs := straight_chord_fourier hσ (u ∘ s) (p ∘ s) k x
  simpa only [Function.comp_apply,smul_smul] using congrArg ((∏ j,a (s j)) • ·) hs

end UV.HeatLinkMarks
