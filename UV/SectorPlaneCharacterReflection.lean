import UV.SectorPlaneLaurentMatching
import UV.CompletedCharacterReconstruction
import UV.BRST

/-! The two source characters on one locked sector plane. The geometric
pole unit is fixed; the unit in the numerator follows the signed momentum. -/
noncomputable section
open Filter Set UV.Carrier
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar coefficient of the normalized running vector is measured
on the geometric pole unit, before either character is read. -/
def Plane.runningSourceNumerator (d : Plane E) (ε : Evolution)
    (t : ℝ) (ht : t ≠ 0) : QuotientCarrier :=
  directed (Complex.I * ((d.eta ε *
    ⟪(d.poleUnit : E), (d.runningUnit t ht : E)⟫ : ℝ) : ℂ))

theorem Plane.running_source_numerator (d : Plane E) (ε : Evolution)
    (t : ℝ) (ht : t ≠ 0) :
    d.runningSourceNumerator ε t ht = directed (Complex.I * ((d.eta ε * axialSign t : ℝ) : ℂ)) := by
  simp [Plane.runningSourceNumerator, Plane.runningUnit, Plane.poleUnit,
    real_inner_smul_right, d.inner_carrier_self]

/-- The positive physical ray on either sector has the oriented numerator
stated in the physical directed template, for any admitted coefficient. -/
theorem Plane.physical_ray_source_covariance (d : Plane E) (ε : Evolution)
    (t : ℝ) (ht : t ≠ 0) (C : ℂ)
    (hphysical : (d.runningUnit t ht : E) = sectorSign d.s • (d.poleUnit : E)) :
    d.runningSourceNumerator ε t ht * directed C =
      directed (((evolutionSign ε : ℂ) * Complex.I) * C) := by
  have hsign : d.eta ε * sectorSign d.s = evolutionSign ε := by
    unfold Plane.eta
    cases d.s <;> simp [sectorSign]
  rw [Plane.runningSourceNumerator, hphysical, real_inner_smul_right]
  simp only [Plane.poleUnit, d.inner_carrier_self, mul_one, hsign, ← directed_mul]
  congr 1
  ring

/-- Projector reconstruction of the full numerator-factorized source, on
the very same finite-height quadratic momentum and the same sector plane.
Both sheet functions are independent in this statement. -/
theorem Plane.oriented_source_projectors (d : Plane E) (ε : Evolution) (h : Height)
    (t : ℝ) (ht : t ≠ 0) (k : Spatial) (plus minus : ℂ → ℂ) :
    let w := shellSquare t k
    let z := d.shiftedShellCoefficient ε h w
    let N := Complex.I * ((d.eta ε * axialSign t : ℝ) : ℂ)
    d.runningSourceNumerator ε t ht * d.laurentCharacterPair ε w plus minus h =
      (N * plus z) • projectorPlus + ((-N) * minus (star z)) • projectorMinus := by
  dsimp only
  rw [d.running_source_numerator, quotient_character_reconstruction
    (directed _ * d.laurentCharacterPair _ _ _ _ _)]
  simp [Plane.laurentCharacterPair, Plane.shiftedShellCoefficient, Plane.poleDenominator, directed]

/-- Collapse to a single directed sheet on a regular nonzero ray is
equivalent to the reflection test at the exact reflected argument. -/
theorem Plane.oriented_source_reflection_iff (d : Plane E) (ε : Evolution) (h : Height)
    (t : ℝ) (ht : t ≠ 0) (k : Spatial) (plus minus : ℂ → ℂ) :
    let w := shellSquare t k
    let z := d.shiftedShellCoefficient ε h w
    let N := Complex.I * ((d.eta ε * axialSign t : ℝ) : ℂ)
    d.runningSourceNumerator ε t ht * d.laurentCharacterPair ε w plus minus h =
        directed (N * plus z) ↔ minus (star z) = star (plus z) := by
  dsimp only
  rw [d.oriented_source_projectors ε h t ht k]
  have hη : d.eta ε ≠ 0 := fun he => by simpa [he] using d.eta_sq ε
  have hr : axialSign t ≠ 0 := fun he => by simpa [he] using axialSign_abs ht
  rw [← quotientCharacterEquiv.injective.eq_iff]
  simp [directed,projectorPlus,projectorMinus,Prod.ext_iff, hη, hr, mul_assoc]

/-- Boundary values are taken after reconstruction. The numerator and the
plane unit already occur in the finite-height expression. -/
theorem Plane.physical_ray_source_boundary (d : Plane E) (ε : Evolution)
    (t : ℝ) (ht : t ≠ 0) (k : Spatial) (plus minus : ℂ → ℂ) {C : ℂ}
    (hphysical : (d.runningUnit t ht : E) = sectorSign d.s • (d.poleUnit : E))
    (hplus : Tendsto (fun h => plus (d.shiftedShellCoefficient ε h (shellSquare t k)))
      poleBoundaryHeights (𝓝 C))
    (hreflect : ∀ᶠ h in poleBoundaryHeights, let z := d.shiftedShellCoefficient ε h (shellSquare t k)
      minus (star z) = star (plus z)) :
    Tendsto (fun h => d.runningSourceNumerator ε t ht *
      d.laurentCharacterPair ε (shellSquare t k) plus minus h)
      poleBoundaryHeights (𝓝 (directed (((evolutionSign ε : ℂ) * Complex.I) * C))) := by
  have hsign : axialSign t = sectorSign d.s := by
    have hv := congrArg (fun v : E => ⟪(d.poleUnit : E), v⟫) hphysical
    simpa [Plane.runningUnit,Plane.poleUnit,real_inner_smul_right,d.inner_carrier_self] using hv
  have hcoef : d.eta ε * axialSign t = evolutionSign ε := by
    rw [hsign,Plane.eta]
    cases d.s <;> simp [sectorSign]
  have H := directed_shell_readout_continuous.continuousAt.tendsto.comp
    (hplus.const_mul ((evolutionSign ε : ℂ) * Complex.I))
  apply H.congr'
  filter_upwards [hreflect] with h hh
  have he := (d.oriented_source_reflection_iff ε h t ht k plus minus).mpr hh
  simpa only [hcoef, mul_comm Complex.I (evolutionSign ε : ℂ)] using he.symm

omit [InnerProductSpace ℝ E] in
/-- On a reflected scalar sheet the separated pole term is the original
vectorial inverse with the directed residue, prior to the running numerator. -/
theorem Plane.reflected_source_pole_part (d : Plane E) (ε : Evolution) (h : Height)
    (w m : ℝ) (Z : ℂ) (plus minus H : ℂ → ℂ)
    (hplus : let z := d.shiftedShellCoefficient ε h w
      plus z = Z/(z - ((m^2 : ℝ) : ℂ)) + H z)
    (hreflect : let z := d.shiftedShellCoefficient ε h w; minus (star z) = star (plus z)) :
    d.laurentCharacterPair ε w plus minus h = directed Z * d.poleInverse ε h (w-m^2) +
      directed (H (d.shiftedShellCoefficient ε h w)) := by
  let z := d.shiftedShellCoefficient ε h w
  have hv : d.laurentCharacterPair ε w plus minus h = directed (plus z) := by
    apply quotientCharacterEquiv.injective
    simp only [Plane.laurentCharacterPair, Plane.poleDenominator, directed, AlgEquiv.apply_symm_apply]
    exact Prod.ext rfl hreflect
  have hd : ((w-m^2 : ℝ) : ℂ) + Complex.I * ((d.eta ε * (h : ℝ) : ℝ) : ℂ) =
      z - ((m^2 : ℝ) : ℂ) := by unfold z Plane.shiftedShellCoefficient; push_cast; ring
  rw [hv,hplus,d.pole_inverse_complex,hd,← directed_mul]
  apply quotientCharacterEquiv.injective
  simp [directed, div_eq_mul_inv, z]

end UV.SectorPlane

namespace UV
/-- Reflection on a deleted neighborhood of a real pole forces conjugate
residues and reflected analytic remainders on a full neighborhood. -/
theorem reflected_laurent_germ_data {p : ℝ} {plus minus hp hm : ℂ → ℂ} {zp zm : ℂ}
    (ap : AnalyticAt ℂ hp (p : ℂ)) (am : AnalyticAt ℂ hm (p : ℂ))
    (cp : plus =ᶠ[𝓝[≠] (p : ℂ)] fun z => zp/(z-p) + hp z)
    (cm : minus =ᶠ[𝓝[≠] (p : ℂ)] fun z => zm/(z-p) + hm z)
    (refl : ∀ᶠ z in 𝓝[≠] (p : ℂ), minus (star z) = star (plus z)) :
    zm = star zp ∧ (fun z => hm (star z)) =ᶠ[𝓝 (p : ℂ)] fun z => star (hp z) := by
  have sc : Tendsto (star : ℂ → ℂ) (𝓝 (p : ℂ)) (𝓝 (p : ℂ)) := by
    simpa using (continuous_star : Continuous (star : ℂ → ℂ)).tendsto (p : ℂ)
  have sn : Tendsto (star : ℂ → ℂ) (𝓝[≠] (p : ℂ)) (𝓝[≠] (p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨sc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ (p : ℂ) at hz
    change star z ≠ (p : ℂ)
    intro e
    apply hz
    simpa using congrArg star e
  have ha : ContinuousAt (fun z : ℂ => hm (star z)) (p : ℂ) := by
    simpa [ContinuousAt, Function.comp_def] using am.continuousAt.tendsto.comp sc
  have hb : ContinuousAt (fun z : ℂ => star (hp z)) (p : ℂ) :=
    (continuous_star.continuousAt.comp ap.continuousAt)
  have he : ∀ᶠ z in 𝓝[≠] (p : ℂ),
      zm / (star z - p) + hm (star z) = star zp / (star z - p) + star (hp z) := by
    filter_upwards [cp,sn.eventually cm,refl] with z hz hzm h
    rw [hzm,hz] at h
    simpa using h
  have hdiff : (fun _ : ℂ => zm - star zp) =ᶠ[𝓝 (p : ℂ)]
      fun z => (star z - p) * (star (hp z) - hm (star z)) := by
    apply (continuousAt_const.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((continuous_star.continuousAt.sub continuousAt_const).mul (hb.sub ha))).mp
    filter_upwards [he,sn.eventually self_mem_nhdsWithin] with z h hz
    have hden := sub_ne_zero.mpr (show star z ≠ (p : ℂ) from hz)
    field_simp [hden] at h
    linear_combination h
  have hres : zm = star zp := sub_eq_zero.mp (by simpa using hdiff.eq_of_nhds)
  refine ⟨hres,(ha.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hb).mp ?_⟩
  filter_upwards [he] with z h
  rw [hres] at h
  exact add_left_cancel h

/-- Full (graded or commuting) source reciprocity is equivalent to the two
characterwise relations. Both unreduced numerators remain arbitrary. -/
theorem quotient_source_matrix_exchange_iff {A P : Type*} [Neg P]
    (plus minus : A → A → P → ℂ) (parity : A → Bool) (i j : A) (p : P) :
    let sign := (koszulSign (parity i && parity j) : ℂ)
    let Q := fun i j p => quotientCharacterEquiv.symm (plus i j p, minus i j p)
    Q i j p = sign • Q j i (-p) ↔
      plus i j p = sign * plus j i (-p) ∧ minus i j p = sign * minus j i (-p) := by
  dsimp only
  rw [← quotientCharacterEquiv.injective.eq_iff]
  simp [Prod.ext_iff]

/-- In intrinsic four-momentum coordinates, the two character readouts of
one translation-invariant source Hessian assemble into the projector
matrix. Its graded reciprocity follows from the derivative algebra. -/
theorem source_hessian_projector_matrix {A I : Type*} [AddCommGroup A] [Module ℚ A]
    (parity : I → Bool) (D : (I × EuclideanSpace ℝ (Fin 4)) → A →ₗ[ℚ] A)
    (W : A) (Tplus Tminus : A →ₗ[ℚ] ℂ)
    (hgraded : ∀ i j, (D i).comp (D j) = koszulSign (parity i.1 && parity j.1) • (D j).comp (D i))
    (htranslation : ∀ i j x y s, sourceHessian D W (i,x+s) (j,y+s) = sourceHessian D W (i,x) (j,y))
    (i j : I) (p : EuclideanSpace ℝ (Fin 4)) :
    let C := fun (T : A →ₗ[ℚ] ℂ) i j => sourceFourier (fun x => T (sourceHessian D W (i,x) (j,0)))
    let Q := fun i j p => quotientCharacterEquiv.symm (C Tplus i j p, C Tminus i j p)
    Q i j p = (C Tplus i j p) • projectorPlus + (C Tminus i j p) • projectorMinus ∧
    Q i j p = (koszulSign (parity i && parity j) : ℂ) • Q j i (-p) := by
  dsimp only
  constructor
  · exact completed_source_matrix_projectors
      (fun i j => sourceFourier (fun x => Tplus (sourceHessian D W (i,x) (j,0))))
      (fun i j => sourceFourier (fun x => Tminus (sourceHessian D W (i,x) (j,0)))) i j p
  · apply (quotient_source_matrix_exchange_iff _ _ parity i j p).mpr
    exact ⟨source_hessian_fourier_exchange parity D W Tplus hgraded htranslation i j p,
      source_hessian_fourier_exchange parity D W Tminus hgraded htranslation i j p⟩

end UV
