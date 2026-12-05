import UV.MovingGaussTransition
import UV.ContinueTwoBandFourierTorus

/-! Smooth zero-mean periodic gauge functions on the original spatial cell.
Only that gauge group occurs in the physical Gauss constraint; its Fourier
coefficients supply the bounded sequence used to compute its Poisson readout. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace UV.MovingGauss
open UV.SectorPlane

def normalizedCell (L : Fin 3 → ℝ) : Measure Spatial :=
  ENNReal.ofReal (∏ i, L i)⁻¹ • volume.restrict (twoBandTorusCell (L 0) (L 1) (L 2))

def smoothGauge (L : Fin 3 → ℝ) : Submodule ℝ (Spatial → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ (∀ i x, f (x+EuclideanSpace.single i (L i)) = f x) ∧
    Integrable f (normalizedCell L) ∧ (∫ x, f x ∂normalizedCell L) = 0}
  zero_mem' := ⟨contDiff_const,fun _ _ => rfl,integrable_zero _ _ _,by simp⟩
  add_mem' := by
    rintro f g ⟨hfc,hfp,hf,hf0⟩ ⟨hgc,hgp,hg,hg0⟩
    refine ⟨hfc.add hgc,fun i x => by simp [hfp,hgp],hf.add hg,?_⟩
    simp [integral_add hf hg,hf0,hg0]
  smul_mem' := by
    rintro s f ⟨hfc,hfp,hf,hf0⟩
    refine ⟨contDiff_const.smul hfc,fun i x => by simp [hfp],hf.const_mul s,?_⟩
    simp [integral_const_mul,hf0]

private theorem coefficient_integrable {μ : Measure Spatial} {f : Spatial → ℝ} (hf : Integrable f μ) (p : Spatial) :
    Integrable (fun x => (f x:ℂ)*phase ⟪p,x⟫_ℝ) μ := by
  apply hf.norm.mono' (hf.ofReal.aestronglyMeasurable.mul
    (show Continuous (fun x => phase ⟪p,x⟫_ℝ) by unfold phase; fun_prop).aestronglyMeasurable)
  filter_upwards with x
  simp

def torusGaugeCoefficients (L δ : Fin 3 → ℝ) : smoothGauge L →ₗ[ℝ] boundedGauge where
  toFun χ := fromGaugePotential δ (normalizedCell L) χ.val
  map_add' f g := by
    apply Subtype.ext
    funext k
    change (∫ x, (((f.val x + g.val x:ℝ):ℂ)*_) ∂_) = _ + _
    simp only [Complex.ofReal_add,add_mul,integral_add (coefficient_integrable f.property.2.2.1 _)
      (coefficient_integrable g.property.2.2.1 _)]
    rfl
  map_smul' r f := by
    apply Subtype.ext
    funext k
    change (∫ x, (((r * f.val x:ℝ):ℂ)*_) ∂_) = r • _
    simp only [Complex.ofReal_mul,mul_assoc, integral_const_mul, Complex.real_smul]
    rfl

/-- The Gauss orbit proof applied to precisely the manuscript's real smooth
periodic zero-mean parameters (no extension of a state to nonsmooth directions
is assumed). At periods Lᵢ the reciprocal spacings are 2π/Lᵢ. -/
theorem physical_gauss_orbit {Y C : Type*} [MeasurableSpace C] (O : Occupied C)
    (L : Fin 3 → ℝ) {d : ℝ} (hd : 0<d) (hL : ∀ i,d ≤ 2*Real.pi/L i)
    {a : Y → ℝ} (hpos : ∀ y,0<a y) (e : ℝ) (m : Y×C) (Ψ : smoothGauge L → ℂ) :
    let δ := fun i => 2*Real.pi/L i
    Gauss ((O.gaussGenerator hd hL hpos e m).comp (torusGaugeCoefficients L δ)) Ψ ↔
      ∀ χ : smoothGauge L, Ψ χ = phase (O.orbitPhase δ a e (torusGaugeCoefficients L δ χ) m)*Ψ 0 := by
  intro δ
  rw [gauss_iff]
  simp [δ,Occupied.gaussGenerator,Occupied.orbitPhase,poissonEvaluation,LinearMap.sum_apply]

/-- Hodge decomposition in a nonharmonic Fourier slot. Both the transverse
representative and the pure-gradient scalar gauge coefficient are unique. -/
theorem nonharmonic_hodge (u : UnitVector Polarization) {k : ℝ} (hk : 0<k) (A : Polarization) :
    ∃! h : ℂ × Polarization, ⟪u.val,h.2⟫_ℂ = 0 ∧ A = h.2 + (Complex.I*(k:ℂ)*h.1) • u.val := by
  let b := ⟪u.val,A⟫_ℂ
  let z := b / (Complex.I*(k:ℂ))
  have hn : Complex.I*(k:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
  have hz : Complex.I*(k:ℂ)*z = b := by exact mul_div_cancel₀ b hn
  have hu : ⟪u.val,u.val⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,u.property]; norm_num
  refine ⟨(z,A-b • u.val),⟨?_,?_⟩,?_⟩
  · simp [b,inner_sub_right,inner_smul_right,hu]
  · simp [hz]
  · rintro ⟨q,P⟩ ⟨hP,hA⟩
    have he := congrArg (fun v => ⟪u.val,v⟫_ℂ) hA
    change b = ⟪u.val,P+(Complex.I*(k:ℂ)*q) • u.val⟫_ℂ at he
    rw [inner_add_right,inner_smul_right,hP,hu,mul_one,zero_add] at he
    have hq : q = z := mul_left_cancel₀ hn (he.symm.trans hz.symm)
    apply Prod.ext hq
    change P = A - b • u.val
    rw [hA]
    change P = P + (Complex.I*(k:ℂ)*q) • u.val - b • u.val
    rw [←he,add_sub_cancel_right]

/-- Dressed endpoint operator between two physical sectors, allowing a change
of global charge and allowing an unbounded transverse representative. -/
def endpointTransport {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] (U : H ≃ₗᵢ[ℂ] H) (T : J ≃ₗᵢ[ℂ] J)
    (O : H →ₗ.[ℂ] J) : H →ₗ.[ℂ] J where
  domain := O.domain.comap U.symm.toLinearEquiv.toLinearMap
  toFun :=
    { toFun := fun x => T (O ⟨U.symm x.val,x.property⟩)
      map_add' := fun x y => by
        have h : (⟨U.symm (x.val+y.val),by simpa using O.domain.add_mem x.property y.property⟩ : O.domain) =
            ⟨U.symm x.val,x.property⟩ + ⟨U.symm y.val,y.property⟩ := Subtype.ext (map_add ..)
        change T (O ⟨U.symm (x.val+y.val),_⟩) = _
        rw [h]
        exact (T.toLinearEquiv.toLinearMap.comp O.toFun).map_add _ _
      map_smul' := fun z x => by
        have h : (⟨U.symm (z • x.val),by simpa using O.domain.smul_mem z x.property⟩ : O.domain) =
            z • ⟨U.symm x.val,x.property⟩ := Subtype.ext (map_smul ..)
        change T (O ⟨U.symm (z • x.val),_⟩) = _
        rw [h]
        exact (T.toLinearEquiv.toLinearMap.comp O.toFun).map_smul _ _ }

theorem endpoint_matrix_elements {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] (U : H ≃ₗᵢ[ℂ] H) (T : J ≃ₗᵢ[ℂ] J)
    (O : H →ₗ.[ℂ] J) (x : O.domain) (y : J) :
    ∃ w : (endpointTransport U T O).domain, w.val = U x ∧
      ⟪T y,endpointTransport U T O w⟫_ℂ = ⟪y,O x⟫_ℂ := by
  have hx : U x.val ∈ (endpointTransport U T O).domain := by
    change U.symm (U x.val) ∈ O.domain
    simp
  refine ⟨⟨U x.val,hx⟩,rfl,?_⟩
  change ⟪T y,T (O ⟨U.symm (U x.val),_⟩)⟫_ℂ = _
  rw [T.inner_map_map]
  congr 2
  exact Subtype.ext (U.symm_apply_apply _)

end UV.MovingGauss
