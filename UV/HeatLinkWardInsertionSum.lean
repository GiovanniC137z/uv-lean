import UV.HeatLinkWardContactDerivative

/-! Complete constant-field insertions in continuum heat-link resolvent
strings. Positive mass also gives an integrable vacuum-subtracted free slot. -/

noncomputable section
open Filter MeasureTheory Real Set UV.SectorPlane
open scoped ENNReal Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

local instance instMeasurableSpaceHeatLinkWardInsertionSum : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkWardInsertionSum : BorelSpace DiracMatrix := ⟨rfl⟩

/-- An integrable directional derivative integrates to zero when the original
matrix function differs from a constant at infinity by an integrable function.
Translation invariance and momenta on the full locked plane are essential. -/
theorem flat_integral_zero (u : UnitVector OSFourSpace)
    (f g : OSFourSpace → DiracMatrix) (c : DiracMatrix)
    (hf : Integrable (fun k => f k-c)) (hg : Integrable g) (mg : Measurable g)
    (hD : ∀ k t, HasDerivAt (fun s : ℝ => f (k+s • u.val)) (g (k+t • u.val)) t) :
    (∫ k, g k) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let G := fun (t : ℝ) (k : OSFourSpace) => g (k+t • u.val)
  have hm : Measurable (Function.uncurry G) := mg.comp (measurable_snd.add (measurable_fst.smul_const _))
  have hi : Integrable (Function.uncurry G) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => hg.comp_add_right (t • u.val), ?_⟩
    change Integrable (fun t => ∫ k, ‖g (k+t • u.val)‖) μ
    simp_rw [show ∀ t : ℝ, (∫ k, ‖g (k+t • u.val)‖) = ∫ k, ‖g k‖ from fun t =>
      integral_add_right_eq_self (fun k => ‖g k‖) _]
    exact integrable_const _
  have hFTC : ∀ᵐ k ∂volume, (∫ t, G t k ∂μ) = (f (k+u.val)-c)-(f k-c) := by
    filter_upwards [hi.prod_left_ae] with k hk
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => hD k t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hk)
    simpa only [μ,G,intervalIntegral.integral_of_le zero_le_one,zero_smul,one_smul,add_zero,
      sub_sub_sub_cancel_right] using h
  have hswap := integral_integral_swap (f := G) hi
  have hshift (t : ℝ) : (∫ k, G t k) = ∫ k, g k := integral_add_right_eq_self g _
  simp_rw [hshift] at hswap
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_congr_ae hFTC,
    integral_sub (hf.comp_add_right _) hf, integral_add_right_eq_self (fun k => f k-c), sub_self] at hswap
  exact hswap

/-- A first variation of one physical matrix-valued word along a constant
unit-polarized probe, retaining its vacuum asymptote for the empty-mark case. -/
private structure SlotJet (u : UnitVector OSFourSpace) where
  value : OSFourSpace → DiracMatrix
  variation : OSFourSpace → DiracMatrix
  asymptote : DiracMatrix
  bounded : MemLp value ∞ volume
  residual : Integrable (fun k => value k-asymptote)
  density : Integrable variation
  measurable : Measurable variation
  valueMeasurable : Measurable value
  differential : ∀ k t, HasDerivAt (fun s : ℝ => value (k+s • u.val)) (variation (k+t • u.val)) t

private def SlotJet.product {u : UnitVector OSFourSpace} (A B : SlotJet u) : SlotJet u where
  value k := A.value k * B.value k
  variation k := A.variation k * B.value k + A.value k * B.variation k
  asymptote := A.asymptote * B.asymptote
  bounded := B.bounded.mul' A.bounded
  residual := by
    have h := (A.residual.mul_of_top_left B.bounded).add (B.residual.const_mul A.asymptote)
    apply h.congr (ae_of_all _ fun k => ?_)
    change (A.value k-A.asymptote)*B.value k + A.asymptote*(B.value k-B.asymptote) = _
    rw [sub_mul,mul_sub]
    abel
  density := (A.density.mul_of_top_left B.bounded).add (B.density.mul_of_top_right A.bounded)
  measurable := (A.measurable.mul B.valueMeasurable).add (A.valueMeasurable.mul B.measurable)
  valueMeasurable := A.valueMeasurable.mul B.valueMeasurable
  differential k t := (A.differential k t).mul (B.differential k t)

private def contactJet {n : ℕ} (v : Vertex n) (u : UnitVector OSFourSpace) {σ : ℝ}
    (hσ : 0<σ) : SlotJet u where
  value := v.contact σ
  variation := (v.addFlat u).contact σ
  asymptote := 0
  bounded := by
    obtain ⟨hM, _, B, _, hB⟩ := continuum_contact σ hσ v
    exact memLp_top_of_bound hM.aestronglyMeasurable B (ae_of_all _ hB)
  residual := by simpa only [sub_zero] using (continuum_contact σ hσ v).2.1
  density := (continuum_contact σ hσ _).2.1
  measurable := (continuum_contact σ hσ _).1
  valueMeasurable := (continuum_contact σ hσ v).1
  differential := flat_contact_derivative v u hσ

private def inverseJet (u : UnitVector OSFourSpace) (b : OSFourSpace) {σ m : ℝ}
    (hσ : 0<σ) (hm : 0<m) : SlotJet u := by
  let R := fun k : OSFourSpace => propagator m σ (k+b)
  let v : Vertex 0 := ⟨fun _ => u,fun _ => 0,b⟩
  let T := v.contact σ
  have hT (k) : T k = mark σ (fun _ : Fin 1 => u) (k+b) := by
    simp [T,v,Vertex.contact,contactAverage,chordShift]
  have mr : Measurable R := (flat_propagator_measurable hm σ).comp (measurable_id.add_const _)
  have br : MemLp R ∞ volume := memLp_top_of_bound mr.aestronglyMeasurable m⁻¹
    (ae_of_all _ fun _ => propagator_norm hm σ _)
  have hiT := (continuum_contact σ hσ v).2.1
  have hmeT := (continuum_contact σ hσ v).1
  refine ⟨R, fun k => -(R k*T k*R k), (m:ℂ)⁻¹ • (1:DiracMatrix), br, ?_,
    ((hiT.mul_of_top_right br).mul_of_top_left br).neg, ((mr.mul hmeT).mul mr).neg, mr, ?_⟩
  · have hn : Integrable (normalizedHeatMultiplier hσ hm) volume := (normalizedHeatMultiplier hσ hm).integrable
    have hz : (m:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
    have hi : Integrable (resolventRemainder m σ) := by
      apply (hn.smul (((m:ℂ)^2)⁻¹)).congr (ae_of_all _ fun k => ?_)
      change ((m:ℂ)^2)⁻¹ • ((m:ℂ)^2 • resolventRemainder m σ k) = resolventRemainder m σ k
      exact inv_smul_smul₀ hz _
    exact hi.comp_add_right b
  · intro k t
    simp only [R,hT]
    simpa only [add_right_comm k _ b] using flat_free_derivative hm σ u (k+b) t

/-- The actual slots in an ordered marked resolvent string. Incoming momenta
at the inverse slots allow a terminal inverse with arbitrary net transfer. -/
inductive ContinuumWardSlot where
  | inverse (incoming : OSFourSpace)
  | contact {n : ℕ} (v : Vertex n)

private def slotJet (s : ContinuumWardSlot) (u : UnitVector OSFourSpace) {σ m : ℝ}
    (hσ : 0<σ) (hm : 0<m) : SlotJet u :=
  match s with
  | .inverse b => inverseJet u b hσ hm
  | .contact v => contactJet v u hσ

private def wordJet (u : UnitVector OSFourSpace) {σ m : ℝ} (hσ : 0<σ) (hm : 0<m)
    (head : ContinuumWardSlot) : List ContinuumWardSlot → SlotJet u
  | [] => slotJet head u hσ hm
  | s::ss => (slotJet head u hσ hm).product (wordJet u hσ hm s ss)

/-- Add the constant unit-polarized photon once in each permitted place.
A charged free slot splits as −R T₁ R, each existing coincident-leg contact
acquires its actual zero-transfer mark, and all other factors keep their order. -/
def continuumWardInsertion (u : UnitVector OSFourSpace) {σ m : ℝ} (hσ : 0<σ) (hm : 0<m)
    (head : ContinuumWardSlot) (rest : List ContinuumWardSlot) (k : OSFourSpace) : DiracMatrix :=
  (wordJet u hσ hm head rest).variation k

/-- The full sum of marked insertions has zero continuum momentum integral,
even for a lone free inverse, at any finite number and arity of contacts.
The matrix cancellation precedes taking the spin trace or imposing
external momentum conservation. -/
theorem continuum_constant_photon_ward (u : UnitVector OSFourSpace) {σ m : ℝ}
    (hσ : 0<σ) (hm : 0<m) (head : ContinuumWardSlot) (rest : List ContinuumWardSlot) :
    Integrable (continuumWardInsertion u hσ hm head rest) ∧
      (∫ k, continuumWardInsertion u hσ hm head rest k) = 0 := by
  let F := wordJet u hσ hm head rest
  exact ⟨F.density, flat_integral_zero u F.value F.variation F.asymptote
    F.residual F.density F.measurable F.differential⟩

end UV.HeatLinkMarks
