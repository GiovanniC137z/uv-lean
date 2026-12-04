import UV.CompletionWilsonSoftRadiusIntegratedPairing

/-! The connected identity for actual Haar-projected interval marks.

The same finite spatial kernels may be evaluated at two independent
Haar points. A measure-preserving permutation places those points
inside each Gaussian sample, and Fubini then identifies the product
of the literal projected marks. Integrability is inherited from the
joint positional Wick product, rather than assumed for the resulting
Fourier observations.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

def softSpatialShuffle (S P T : Type*) [MeasurableSpace S] [MeasurableSpace P]
    [MeasurableSpace T] : (S × P) × T ≃ᵐ (S × T) × P :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl S).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem soft_spatial_shuffle_preserving {S P T : Type*}
    [MeasurableSpace S] [MeasurableSpace P] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure P) (ρ : Measure T)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (softSpatialShuffle S P T) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) :=
  (measurePreserving_prodAssoc μ ρ ν).symm.comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))).comp
      (measurePreserving_prodAssoc μ ν ρ))

theorem soft_spatial_integral_shuffle {S P T : Type*}
    [MeasurableSpace S] [MeasurableSpace P] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure P) (ρ : Measure T)
    [SFinite μ] [SFinite ν] [SFinite ρ]
    (F : (S × T) × P → ℂ) (hF : Integrable F ((μ.prod ρ).prod ν)) :
    Integrable (fun y : S × P => ∫ x, F ((y.1, x), y.2) ∂ρ) (μ.prod ν) ∧
      (∫ y : S × P, ∫ x, F ((y.1, x), y.2) ∂ρ ∂μ.prod ν) =
        ∫ y, F y ∂(μ.prod ρ).prod ν := by
  have pres := soft_spatial_shuffle_preserving μ ν ρ
  have hi := pres.integrable_comp_of_integrable hF
  refine ⟨hi.integral_prod_left, ?_⟩
  exact (integral_prod _ hi).symm.trans (pres.integral_comp' F)

theorem soft_spatial_product_integral (f g : Torus → ℝ) (A : ℂ) :
    (∫ x : Torus × Torus, A * ((f x.1 * g x.2 : ℝ) : ℂ) ∂Mtorus.prod Mtorus) =
      A * (((∫ x, f x ∂Mtorus) * (∫ x, g x ∂Mtorus) : ℝ) : ℂ) := by
  rw [integral_const_mul, integral_complex_ofReal, integral_prod_mul]

def softRadiusProjectedMark (R : ℝ) (Z : IntervalSlot → PhotonSample → ℝ)
    (g : WilsonGeometry) (z : PhotonSample × PhotonSample)
    (j : Fin 4) (b : Bool) (n : ℕ) (w : Torus → ℝ) : ℝ :=
  ∫ x, w x * softRadiusJointReadout R Z g z (.inl (j, b, x)) ^ n ∂Mtorus

def softRadiusProjectedQuadrature (g : WilsonGeometry) (p : TorusMode)
    (probe : Fin 4) (a : ℂ) (j : Fin 4) (b : Bool) (n : ℕ) (w : Torus → ℝ) : ℝ :=
  ∫ x, w x * softTransverseIntervalQuadrature g p probe a (j, b, x) ^ n ∂Mtorus

section Prepared

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
variable (g : S → WilsonGeometry) (mg : Measurable g)
variable (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
variable {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
variable {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
variable (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))

include hd mg depth field hZ

/-- The two real projected first marks retain both Wick pairings.
For a repeated boundary quadrature these coincide and give two. -/
theorem soft_radius_projected_amputated_pair {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a : ℂ)
    (j k : Fin 4) (b c : Bool) (u v : S → Torus → ℝ)
    (mu : Measurable (Function.uncurry u)) (mv : Measurable (Function.uncurry v))
    {Cu Cv : ℝ} (hu : 0 ≤ Cu) (_hv : 0 ≤ Cv)
    (bu : ∀ s x, ‖u s x‖ ≤ Cu) (bv : ∀ s x, ‖v s x‖ ≤ Cv)
    (B : S → ℂ) (mB : Measurable B) {C : ℝ} (hC : 0 ≤ C) (cap : ∀ s, ‖B s‖ ≤ C) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : S × PhotonSample × PhotonSample => B t.1 *
      ((softRadiusCenteredBoundary hR Z (g t.1) A A t.2 *
        (softRadiusProjectedMark R Z (g t.1) t.2 j b 1 (u t.1) *
          softRadiusProjectedMark R Z (g t.1) t.2 k c 1 (v t.1)) : ℝ) : ℂ)
    let G := fun s => B s * ((2 * wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 *
      (softRadiusProjectedQuadrature (g s) p probe a j b 1 (u s) *
        softRadiusProjectedQuadrature (g s) p probe a k c 1 (v s)) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ Integrable G μ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂μ.prod (ν.prod ν)) = ∫ s, G s ∂μ := by
  intro A F G
  let ρ := Mtorus.prod Mtorus
  let g' := fun s : S × Torus × Torus => g s.1
  have mg' : Measurable g' := mg.comp measurable_fst
  have depth' : MeasurePreserving (fun s : S × Torus × Torus => (g' s).1)
      (μ.prod ρ) (normalizedReturn d) := depth.comp measurePreserving_fst
  let W := fun s : S × Torus × Torus => B s.1 * ((u s.1 s.2.1 * v s.1 s.2.2 : ℝ) : ℂ)
  have mW : Measurable W := (mB.comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp
      ((mu.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (mv.comp (measurable_fst.prodMk measurable_snd.snd))))
  have bound (s : S × Torus × Torus) : ‖W s‖ ≤ C * (Cu * Cv) := by
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (cap _) (mul_le_mul (bu _ _) (bv _ _) (abs_nonneg _) hu)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC
  have raw := soft_radius_prepared_amputated_pair hR hd g' mg' depth' field hZ hp probe hpj a a
    j k b c (fun s => s.2.1) (fun s => s.2.2) measurable_snd.fst measurable_snd.snd W mW bound
  let P := fun t : (S × Torus × Torus) × PhotonSample × PhotonSample => W t.1 *
    ((softRadiusCenteredBoundary hR Z (g' t.1) A A t.2 *
      (softRadiusJointReadout R Z (g' t.1) t.2 (.inl (j, b, t.1.2.1)) *
        softRadiusJointReadout R Z (g' t.1) t.2 (.inl (k, c, t.1.2.2))) : ℝ) : ℂ)
  let Q := fun s : S × Torus × Torus => W s *
    ((wilsonBoundaryTransfer (g' s).1 (softRadiusEnergy R p) ^ 2 *
      (softTransverseIntervalQuadrature (g' s) p probe a (j, b, s.2.1) *
          softTransverseIntervalQuadrature (g' s) p probe a (k, c, s.2.2) +
        softTransverseIntervalQuadrature (g' s) p probe a (k, c, s.2.2) *
          softTransverseIntervalQuadrature (g' s) p probe a (j, b, s.2.1)) : ℝ) : ℂ)
  have shuffled := soft_spatial_integral_shuffle μ (ν.prod ν) ρ P raw.1
  have left (t : S × PhotonSample × PhotonSample) : (∫ x, P ((t.1, x), t.2) ∂ρ) = F t := by
    have integrand : (fun x : Torus × Torus => P ((t.1, x), t.2)) = fun x =>
        (B t.1 * (softRadiusCenteredBoundary hR Z (g t.1) A A t.2 : ℂ)) *
          (((u t.1 x.1 * softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, b, x.1))) *
            (v t.1 x.2 * softRadiusJointReadout R Z (g t.1) t.2 (.inl (k, c, x.2))) : ℝ) : ℂ) := by
      funext x
      dsimp only [P, W, g']
      push_cast
      ring
    rw [integrand]
    dsimp only [ρ]
    rw [soft_spatial_product_integral (fun x => u t.1 x * softRadiusJointReadout R Z (g t.1) t.2 (.inl (j,b,x)))
      (fun x => v t.1 x * softRadiusJointReadout R Z (g t.1) t.2 (.inl (k,c,x))) _]
    simp only [F, softRadiusProjectedMark, pow_one, Complex.ofReal_mul]
    ring
  have right (s : S) : (∫ x, Q (s, x) ∂ρ) = G s := by
    have integrand : (fun x : Torus × Torus => Q (s, x)) = fun x =>
        (B s * ((2 * wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ)) *
          (((u s x.1 * softTransverseIntervalQuadrature (g s) p probe a (j, b, x.1)) *
            (v s x.2 * softTransverseIntervalQuadrature (g s) p probe a (k, c, x.2)) : ℝ) : ℂ) := by
      funext x
      dsimp only [Q, W, g']
      push_cast
      ring
    rw [integrand]
    dsimp only [ρ]
    rw [soft_spatial_product_integral (fun x => u s x * softTransverseIntervalQuadrature (g s) p probe a (j,b,x))
      (fun x => v s x * softTransverseIntervalQuadrature (g s) p probe a (k,c,x)) _]
    simp only [G, softRadiusProjectedQuadrature, pow_one, Complex.ofReal_mul]
    ring
  have hF : Integrable F (μ.prod (ν.prod ν)) := shuffled.1.congr (.of_forall left)
  have hG : Integrable G μ := raw.2.1.integral_prod_left.congr (.of_forall right)
  refine ⟨hF, hG, ?_⟩
  calc
    _ = (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, P t ∂(μ.prod ρ).prod (ν.prod ν)) := by
      rw [← shuffled.2]
      exact congrArg (fun z : ℂ => (softRadiusEnergy R p : ℂ) ^ 2 * z)
        (integral_congr_ae (.of_forall left)).symm
    _ = ∫ s, Q s ∂μ.prod ρ := raw.2.2
    _ = ∫ s, G s ∂μ := by
      rw [integral_prod _ raw.2.1]
      exact integral_congr_ae (.of_forall right)

/-- A second electric mark is a single Haar projection of the
square of one signed interval. Its connected contraction supplies
the same factor two as the two first-mark term. -/
theorem soft_radius_projected_amputated_contact {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a : ℂ)
    (j : Fin 4) (b : Bool) (u : S → Torus → ℝ)
    (mu : Measurable (Function.uncurry u))
    {Cu : ℝ} (_hu : 0 ≤ Cu) (bu : ∀ s x, ‖u s x‖ ≤ Cu)
    (B : S → ℂ) (mB : Measurable B) {C : ℝ} (hC : 0 ≤ C) (cap : ∀ s, ‖B s‖ ≤ C) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : S × PhotonSample × PhotonSample => B t.1 *
      ((softRadiusCenteredBoundary hR Z (g t.1) A A t.2 *
        softRadiusProjectedMark R Z (g t.1) t.2 j b 2 (u t.1) : ℝ) : ℂ)
    let G := fun s => B s * ((2 * wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 *
      softRadiusProjectedQuadrature (g s) p probe a j b 2 (u s) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ Integrable G μ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂μ.prod (ν.prod ν)) = ∫ s, G s ∂μ := by
  intro A F G
  let g' := fun s : S × Torus => g s.1
  have mg' : Measurable g' := mg.comp measurable_fst
  have depth' : MeasurePreserving (fun s : S × Torus => (g' s).1)
      (μ.prod Mtorus) (normalizedReturn d) := depth.comp measurePreserving_fst
  let W := fun s : S × Torus => B s.1 * (u s.1 s.2 : ℂ)
  have mW : Measurable W := (mB.comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp mu)
  have bound (s : S × Torus) : ‖W s‖ ≤ C * Cu := by
    simpa only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul (cap s.1) (bu s.1 s.2) (norm_nonneg _) hC
  have raw := soft_radius_prepared_amputated_pair hR hd g' mg' depth' field hZ hp probe hpj a a
    j j b b Prod.snd Prod.snd measurable_snd measurable_snd W mW bound
  let P := fun t : (S × Torus) × PhotonSample × PhotonSample => W t.1 *
    ((softRadiusCenteredBoundary hR Z (g' t.1) A A t.2 *
      softRadiusJointReadout R Z (g' t.1) t.2 (.inl (j, b, t.1.2)) ^ 2 : ℝ) : ℂ)
  let Q := fun s : S × Torus => W s *
    ((2 * wilsonBoundaryTransfer (g' s).1 (softRadiusEnergy R p) ^ 2 *
      softTransverseIntervalQuadrature (g' s) p probe a (j, b, s.2) ^ 2 : ℝ) : ℂ)
  have hP : Integrable P ((μ.prod Mtorus).prod (ν.prod ν)) := by
    simpa only [P, pow_two] using raw.1
  have hQ : Integrable Q (μ.prod Mtorus) := by
    simpa only [Q, pow_two, two_mul, mul_add, add_mul, mul_assoc] using raw.2.1
  have equation : (softRadiusEnergy R p : ℂ) ^ 2 *
      (∫ t, P t ∂(μ.prod Mtorus).prod (ν.prod ν)) = ∫ s, Q s ∂μ.prod Mtorus := by
    simpa only [P, Q, pow_two, two_mul, mul_add, add_mul, mul_assoc] using raw.2.2
  have shuffled := soft_spatial_integral_shuffle μ (ν.prod ν) Mtorus P hP
  have left (t : S × PhotonSample × PhotonSample) : (∫ x, P ((t.1, x), t.2) ∂Mtorus) = F t := by
    have integrand : (fun x => P ((t.1, x), t.2)) = fun x =>
        (B t.1 * (softRadiusCenteredBoundary hR Z (g t.1) A A t.2 : ℂ)) *
          ((u t.1 x * softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, b, x)) ^ 2 : ℝ) : ℂ) := by
      funext x
      dsimp only [P, W, g']
      push_cast
      ring
    rw [integrand, integral_const_mul, integral_complex_ofReal]
    simp only [F, softRadiusProjectedMark, Complex.ofReal_mul]
    ring
  have right (s : S) : (∫ x, Q (s, x) ∂Mtorus) = G s := by
    have integrand : (fun x => Q (s, x)) = fun x =>
        (B s * ((2 * wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ)) *
          ((u s x * softTransverseIntervalQuadrature (g s) p probe a (j, b, x) ^ 2 : ℝ) : ℂ) := by
      funext x
      dsimp only [Q, W, g']
      push_cast
      ring
    rw [integrand, integral_const_mul, integral_complex_ofReal]
    simp only [G, softRadiusProjectedQuadrature, Complex.ofReal_mul]
    ring
  refine ⟨shuffled.1.congr (.of_forall left), hQ.integral_prod_left.congr (.of_forall right), ?_⟩
  calc
    _ = (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, P t ∂(μ.prod Mtorus).prod (ν.prod ν)) := by
      rw [← shuffled.2]
      exact congrArg (fun z : ℂ => (softRadiusEnergy R p : ℂ) ^ 2 * z)
        (integral_congr_ae (.of_forall left)).symm
    _ = ∫ s, Q s ∂μ.prod Mtorus := equation
    _ = ∫ s, G s ∂μ := by
      rw [integral_prod _ hQ]
      exact integral_congr_ae (.of_forall right)

end Prepared

end UV.WilsonSoft
