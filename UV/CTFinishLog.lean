import UV.CTFinishAction

/-! The relative hopping logarithm is constructed along the gapped
pencil. Exponentiation recovers the endpoint determinant divided by
the on-site determinant, with no choice of principal logarithm. -/

noncomputable section
open MeasureTheory Matrix Set Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace UV.SectorPlane

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def ctPencil (D T : P → Mat) (t : ℝ) (y : P) := D y + (t:ℂ) • T y

def ctLog (D T : P → Mat) (y : P) :=
  ∫ t in Icc (0:ℝ) 1, ctJacobi (ctPencil D T t) T y

variable {D T : P → Matrix ι ι ℂ}

omit [NormedSpace ℝ P] in
theorem ct_gapped_neighborhood (hD : Continuous D) (hT : Continuous T) {y : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t y)) :
    ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t z) := by
  let f := fun z : P × ℝ => ctPencil D T z.2 z.1
  have hc : Continuous f := by unfold f ctPencil; fun_prop
  have hop : IsOpen {z | IsUnit (f z)} := Units.isOpen.preimage hc
  have hs : ({y} : Set P) ×ˢ Icc (0:ℝ) 1 ⊆ {z | IsUnit (f z)} := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    change z = y at hz
    subst z
    exact hu t ht
  obtain ⟨u,v,ho,_,hy,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hop hs
  exact (ho.eventually_mem (hy rfl)).mono fun z hz t ht => @h (z,t) ⟨hz,hv ht⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem ct_log_exp {y : P} (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t y)) :
    Complex.exp (ctLog D T y) = (D y + T y).det / (D y).det := by
  let F := fun t => ctJacobi (ctPencil D T t) T y
  let p := fun t => ctPencil D T t y
  let d := fun t => (p t).det
  let L := fun t => ∫ u in (0:ℝ)..t, F u
  have hp : Continuous p := by unfold p ctPencil; fun_prop
  have hop : IsOpen {t | IsUnit (p t)} := Units.isOpen.preimage hp
  have hc : ContinuousOn F {t | IsUnit (p t)} := by
    intro t ht
    have hi : ContinuousAt Ring.inverse (p t) := (differentiableAt_inverse (𝕜 := ℝ) ht).continuousAt
    have hi' : ContinuousAt (fun s => (p s)⁻¹) t := by
      simp only [Matrix.nonsing_inv_eq_ringInverse]
      exact hi.comp hp.continuousAt
    simp only [F,ctJacobi_trace]
    exact ((Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.continuous.continuousAt.comp (hi'.mul (continuousAt_const (y := T y)))).continuousWithinAt
  have hj (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt L (F t) t := by
    have hI : uIcc 0 t ⊆ {u | IsUnit (p u)} := by
      rw [uIcc_of_le ht.1]
      exact fun u h => hu u ⟨h.1,h.2.trans ht.2⟩
    exact intervalIntegral.integral_hasDerivAt_right (hc.mono hI).intervalIntegrable
      (hc.stronglyMeasurableAtFilter hop t (hu t ht)) (hc.continuousAt (hop.mem_nhds (hu t ht)))
  let G := fun t => Complex.exp (-L t) * d t
  have hG (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt G 0 t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd : HasDerivAt d ((p t).adjugate * T y).trace t :=
      (UV.matrix_pencil_parameter_hasDerivAt (D y) (T y) t).comp_ofReal
    have hd0 : d t ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hu t ht)).ne_zero
    have he : F t = ((p t).adjugate * T y).trace / d t := by
      unfold F ctJacobi
      rw [UV.matrix_pencil_parameter_deriv]
    convert (hj t ht).neg.cexp.mul hd using 1
    dsimp only
    rw [he]
    field_simp
    ring
  have hz : G 1 - G 0 = 0 := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt hG (intervalIntegrable_const)]
    simp
  have hL : L 1 = ctLog D T y := by
    unfold ctLog L
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  have h := sub_eq_zero.mp hz
  have hL0 : L 0 = 0 := by simp [L]
  simp only [G,hL,hL0,Complex.exp_zero,inv_one,one_mul,d,p,ctPencil,Complex.ofReal_one,
    Complex.ofReal_zero,one_smul,zero_smul,add_zero,Complex.exp_neg] at h
  have hd0 : (D y).det ≠ 0 := by
    simpa [ctPencil] using ((Matrix.isUnit_iff_isUnit_det _).mp (hu 0 ⟨le_rfl,zero_le_one⟩)).ne_zero
  rw [eq_div_iff hd0,← h,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end UV.SectorPlane
