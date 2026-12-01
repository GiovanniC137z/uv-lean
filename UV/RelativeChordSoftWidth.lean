import UV.RelativeChordSoftGraph

/-! A bound uniform in both external transfers on the absolute continuum
two-probe graph. The scale factor is the exact four-dimensional volume
Jacobian, including for arbitrarily large heat widths. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
local instance relativeChordSoftWidthMeasurable : MeasurableSpace DiracMatrix := borel _
local instance relativeChordSoftWidthBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem contact_volume (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ σ : ℝ, 0<σ → ∀ v : Vertex n,
      (∀ k, ‖v.contact σ k‖≤C*σ^n) ∧ Integrable (v.contact σ) ∧
      (∫ k, ‖v.contact σ k‖) ≤ D*σ^n*(σ^4)⁻¹ := by
  obtain ⟨C,hC,H⟩ := marked_decay n 6
  let J := ∫ k, normalPacketWeight k
  have hJ : 0≤J := integral_nonneg (fun k => by dsimp [normalPacketWeight]; positivity)
  refine ⟨C,C*J,hC,mul_nonneg hC hJ,?_⟩
  intro σ hs v
  apply (contact_average_bounds (twoBandPathFractions (n+1)) volume σ v.directions _ (chordShift_measurable ..) _ _ ?_).2
  intro t
  let z := chordShift v.incoming v.transfers t
  let w := fun k : OSFourSpace => normalPacketWeight (σ • (k+z))
  have wi : Integrable w := (measurePreserving_add_right volume z).integrable_comp_of_integrable
    ((integrable_comp_smul_iff volume normalPacketWeight hs.ne').mpr normal_packet_weight_integrable)
  have mass : (∫ k,w k)=(σ^4)⁻¹*J := by
    change (∫ k,(fun x : OSFourSpace => normalPacketWeight (σ • x)) (k+z))=_
    rw [integral_add_right_eq_self (fun x : OSFourSpace => normalPacketWeight (σ • x)) z,Measure.integral_comp_smul_of_nonneg volume normalPacketWeight σ (hR:=hs.le),
      finrank_euclideanSpace_fin,smul_eq_mul]
  have hn := mul_nonneg hC (pow_nonneg hs.le n)
  have bd k : ‖mark σ v.directions (k+z)‖≤C*σ^n*w k := by
    dsimp only [w,normalPacketWeight]
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact H σ hs _ _
  have hi := (wi.const_mul (C*σ^n)).mono' ((mark_continuous σ v.directions).measurable.comp
    (measurable_id.add_const z)).aestronglyMeasurable (ae_of_all _ bd)
  refine ⟨fun k => (bd k).trans (mul_le_of_le_one_right hn ?_),hi,?_⟩
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  · apply (integral_mono hi.norm (wi.const_mul _) bd).trans_eq
    rw [integral_const_mul,mass]
    ring

/-- After absolute integration the bubble costs at most a constant times
σ⁻⁴ and the direct contact at most a constant times σ⁻³. The constants are
independent of the common width, external momentum, and unit direction. -/
theorem relative_chord_polarization_width_bound {m : ℝ} (hm : 0<m) (e : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → ∀ (u : ConeUnitDirection) (p : OSFourSpace),
      (∫ k, ‖relativePolarization m σ e u p k‖) ≤ C*(1+(σ^4)⁻¹) := by
  obtain ⟨A,B,hA,hB,H⟩ := contact_volume 0
  obtain ⟨_,D,_,hD,T⟩ := contact_volume 1
  let a := e^2*4*m⁻¹
  let b := a*m⁻¹*A
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  refine ⟨a*D+b*B,by positivity,?_⟩
  intro σ hs u p
  let v := transferVertex u 0 (fun _ : Fin 1 => 1) p
  let w := transferVertex u 1 (fun _ : Fin 1 => -1) p
  let t := transferVertex u 0 ![1,-1] p
  obtain ⟨_,vi,vb⟩ := H σ hs v
  obtain ⟨wb,_,_⟩ := H σ hs w
  obtain ⟨_,ti,tb⟩ := T σ hs t
  simp only [pow_zero,mul_one,pow_one] at wb vb tb
  let g := fun k => a*‖t.contact σ k‖+b*‖v.contact σ k‖
  have gi : Integrable g := (ti.norm.const_mul a).add (vi.norm.const_mul b)
  have unitBlock {n : ℕ} (V : Vertex n) k : ‖V.blockAtWidths m 0 σ k‖≤m⁻¹*‖V.contact σ k‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (propagator_norm hm 0 _) (norm_nonneg _))
  have bd k : ‖relativePolarization m σ e u p k‖≤g k := by
    rw [relativePolarization,norm_mul,Real.norm_of_nonneg (sq_nonneg e)]
    apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_sub_le ..)) (sq_nonneg e)).trans
    have wb' := (unitBlock w k).trans (mul_le_mul_of_nonneg_left (wb k) (inv_nonneg.mpr hm.le))
    have vb' := (norm_mul_le (v.blockAtWidths m 0 σ k) (w.blockAtWidths m 0 σ k)).trans
      (mul_le_mul (unitBlock v k) wb' (norm_nonneg _) (by positivity))
    have tr (M : DiracMatrix) {z : ℝ} (hh : ‖M‖≤z) := (wilson_trace_le_opnorm M).trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4))
    exact (mul_le_mul_of_nonneg_left (add_le_add (tr _ (unitBlock t k)) (tr _ vb')) (sq_nonneg e)).trans_eq (by dsimp only [a,b,g]; ring)
  have fi := gi.mono' (((relative_chord_polarization_continuous hm hs e u).comp
    ((continuous_const (y:=p)).prodMk continuous_id)).aestronglyMeasurable) (ae_of_all _ bd)
  apply (integral_mono fi.norm gi bd).trans
  dsimp only [g]
  rw [integral_add (ti.norm.const_mul a) (vi.norm.const_mul b),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left tb ha) (mul_le_mul_of_nonneg_left vb hb)).trans
  have scale : σ*(σ^4)⁻¹≤1+(σ^4)⁻¹ := by
    rw [←div_eq_mul_inv,div_le_iff₀ (pow_pos hs 4),add_mul,one_mul,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
    by_cases h : σ≤1
    · nlinarith only [h,pow_nonneg hs.le 4]
    · nlinarith only [le_self_pow₀ ((lt_of_not_ge h).le) (by decide : (4:ℕ)≠0)]
  calc
    _ = a*D*(σ*(σ^4)⁻¹)+b*B*(σ^4)⁻¹ := by ring
    _ ≤ a*D*(1+(σ^4)⁻¹)+b*B*(1+(σ^4)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left scale (mul_nonneg ha hD))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hb hB))
    _ = _ := by ring

end UV.RelativeSoft
