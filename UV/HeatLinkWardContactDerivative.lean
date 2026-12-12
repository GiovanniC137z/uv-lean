import UV.HeatLinkContinuumFlatWard

/-! The differentiated physical straight-chord contacts and the free
inverse slots that occur together in the flat-field Ward cancellation. -/
noncomputable section

open MeasureTheory Real Filter Set UV.SectorPlane
open scoped ContDiff Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatLinkMarks

local instance instMeasurableSpaceHeatLinkWardContactDerivative : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkWardContactDerivative : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem line_deriv (k : OSFourSpace) (u : UnitVector OSFourSpace) (t : ℝ) :
    HasDerivAt (fun s : ℝ => k+s • u.val) u.val t := by
  simpa only [one_smul] using ((hasDerivAt_id t).smul_const u.val).const_add k

/-- Directional translation of the Gaussian multiplier adds exactly one
physical Wilson mark with the same unit direction. -/
theorem flat_mark_derivative {n : ℕ} (σ : ℝ) (u : UnitVector OSFourSpace)
    (w : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mark σ w (k+s • u.val))
      (mark σ (Fin.cons u w) (k+t • u.val)) t := by
  let m := fun i : Fin n => (w i).val
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => OSFourSpace) DiracMatrix m
  have hd := ((kinetic_smooth σ).differentiable_iteratedFDeriv
    (show (n : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.coe_lt_top n)
    (k+t • u.val)).hasFDerivAt
  have hh := ev.hasFDerivAt.comp_hasDerivAt t (hd.comp_hasDerivAt t (line_deriv k u t))
  exact hh

/-- The derivative of an unmarked free inverse is the insertion sandwiched
between inverses with its inverse-variation sign. -/
theorem flat_free_derivative {m : ℝ} (hm : 0<m) (σ : ℝ) (u : UnitVector OSFourSpace)
    (k : OSFourSpace) (t : ℝ) :
    let q := k+t • u.val
    HasDerivAt (fun s : ℝ => propagator m σ (k+s • u.val))
      (-(propagator m σ q * mark σ (fun _ : Fin 1 => u) q * propagator m σ q)) t := by
  let q := k+t • u.val
  let D := fun z => (m:ℂ) • (1:DiracMatrix)+kinetic σ z
  let w := Real.exp (-(σ^2*‖q‖^2)) • q
  have hD : D q = freeDiracSymbol m w := by
    change (m:ℂ) • (1:DiracMatrix) + kinetic σ q = compressedCliffordVertex w + _
    rw [add_comm, kinetic]
    exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  have hunit : IsUnit (D q) := hD ▸ Matrix.isUnit_of_right_inverse (freeDiracSymbol_mul_propagator hm w)
  let unit := hunit.unit
  have hu : (↑unit : DiracMatrix) = D q := hunit.unit_spec
  have hd : HasDerivAt (fun s : ℝ => D (k+s • u.val))
      (mark σ (fun _ : Fin 1 => u) q) t := by
    have H := ((kinetic_smooth σ).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt t (line_deriv k u t)
    simpa only [D, q, mark, iteratedFDeriv_one_apply] using H.const_add ((m:ℂ) • (1:DiracMatrix))
  have invd := hasFDerivAt_ringInverse (𝕜 := ℝ) unit
  rw [hu] at invd
  have h := invd.comp_hasDerivAt t hd
  have hR : (↑unit⁻¹ : DiracMatrix) = propagator m σ q := by
    change _ = (D q)⁻¹
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [propagator, Matrix.nonsing_inv_eq_ringInverse, q, D, Function.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hR] using h

/-- Insertion of a zero-transfer photon on the same physical Wilson chord.
All original labelled transfers and the incoming sector momentum remain fixed. -/
def Vertex.addFlat {n : ℕ} (v : Vertex n) (u : UnitVector OSFourSpace) : Vertex (n+1) where
  directions := Fin.cons u v.directions
  transfers := Fin.cons 0 v.transfers
  incoming := v.incoming

theorem addFlat_contact {n : ℕ} (v : Vertex n) (u : UnitVector OSFourSpace)
    (σ : ℝ) (k : OSFourSpace) :
    (v.addFlat u).contact σ k = contactAverage (twoBandPathFractions (n+1)) σ
      (Fin.cons u v.directions) (chordShift v.incoming v.transfers) k := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n+1)+1) => ℝ) 0
  let F := fun t : Fin (n+1) → ℝ =>
    mark σ (Fin.cons u v.directions) (k+chordShift v.incoming v.transfers t)
  have hF : Measurable F := (mark_continuous _ _).measurable.comp
    (measurable_const.add <| chordShift_measurable ..)
  have he : MeasurePreserving e (twoBandPathFractions ((n+1)+1))
      (μ.prod (twoBandPathFractions (n+1))) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hp := (measurePreserving_snd (μ := μ) (ν := twoBandPathFractions (n+1))).comp he
  change (∫ t, mark σ (Fin.cons u v.directions)
    (k+chordShift v.incoming (Fin.cons 0 v.transfers) t) ∂_) = ∫ t, F t ∂_
  have hs (t : Fin ((n+1)+1) → ℝ) :
      chordShift v.incoming (Fin.cons 0 v.transfers) t =
        chordShift v.incoming v.transfers (e t).2 := by
    unfold chordShift
    rw [Fin.sum_univ_succ]
    simp [e, Fin.tail]
  simp_rw [hs]
  change (∫ t, F ((Prod.snd ∘ e) t) ∂_) = ∫ t, F t ∂_
  rw [← integral_map hp.measurable.aemeasurable (hF.aestronglyMeasurable), hp.map_eq]

/-- Differentiate the actual contact averaged over its cube. The right side
averages over one additional independent straight-link parameter. -/
theorem flat_contact_derivative {n : ℕ} (v : Vertex n) (u : UnitVector OSFourSpace)
    {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v.contact σ (k+s • u.val))
      ((v.addFlat u).contact σ (k+t • u.val)) t := by
  rw [addFlat_contact]
  let ν := twoBandPathFractions (n+1)
  let X := chordShift v.incoming v.transfers
  let F := fun (s : ℝ) τ => mark σ v.directions ((k+s • u.val)+X τ)
  let D := fun (s : ℝ) τ => mark σ (Fin.cons u v.directions) ((k+s • u.val)+X τ)
  have hX : Measurable X := chordShift_measurable ..
  have hf (s : ℝ) : AEStronglyMeasurable (F s) ν := ((mark_continuous _ _).measurable.comp
    (measurable_const.add hX)).aestronglyMeasurable
  have hd (s : ℝ) : AEStronglyMeasurable (D s) ν := ((mark_continuous _ _).measurable.comp
    (measurable_const.add hX)).aestronglyMeasurable
  obtain ⟨B, _, hB⟩ := marked_decay n 0
  obtain ⟨C, _, hC⟩ := marked_decay (n+1) 0
  have hi : Integrable (F t) ν :=
    (integrable_const (B*σ^n)).mono' (hf t) (ae_of_all _ fun τ => by
      simpa [F] using hB σ hσ v.directions ((k+t • u.val)+X τ))
  have hder (τ s) : HasDerivAt (fun s => F s τ) (D s τ) s := by
    simpa only [F,D,add_right_comm k _ (X τ)] using
      flat_mark_derivative σ u v.directions (k+X τ) s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := t) (F := F) (F' := D)
    (bound := fun _ => C*σ^(n+1)) (show (0:ℝ)<1 by norm_num) (Eventually.of_forall hf)
    hi (hd t) (ae_of_all _ fun τ s _ => by
      simpa [D] using hC σ hσ (Fin.cons u v.directions) ((k+s • u.val)+X τ))
    (integrable_const _) (ae_of_all _ fun τ s _ => hder τ s)).2

end UV.HeatLinkMarks
