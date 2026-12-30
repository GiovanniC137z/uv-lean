import UV.RelativeChordSoftWidth

/-! Keep both mass and width powers before taking the radial average. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
open private contact_volume from UV.RelativeChordSoftWidth
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

def widthCost (m σ : ℝ) := (m⁻¹)^2*(σ^4)⁻¹+m⁻¹*(σ^3)⁻¹

theorem separate : ∃ C : ℝ, 0≤C ∧ ∀ {m : ℝ}, 0<m → ∀ (e : ℝ) {σ : ℝ}, 0<σ →
    ∀ (u : ConeUnitDirection) (p : OSFourSpace), Integrable (relativePolarization m σ e u p) ∧
    (∫ k, ‖relativePolarization m σ e u p k‖) ≤ C*e^2*widthCost m σ := by
  obtain ⟨A,B,hA,hB,H⟩ := contact_volume 0
  obtain ⟨_,D,_,hD,T⟩ := contact_volume 1
  refine ⟨4*D+4*A*B,by positivity,?_⟩
  intro m hm e σ hs u p
  let a := e^2*4*m⁻¹
  let b := a*m⁻¹*A
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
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
  refine ⟨fi,?_⟩
  apply (integral_mono fi.norm gi bd).trans
  dsimp only [g]
  rw [integral_add (ti.norm.const_mul a) (vi.norm.const_mul b),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left tb ha) (mul_le_mul_of_nonneg_left vb hb)).trans
  have w3 : σ*(σ^4)⁻¹=(σ^3)⁻¹ := by field_simp
  calc
    _ = 4*D*e^2*(m⁻¹*(σ^3)⁻¹)+4*A*B*e^2*((m⁻¹)^2*(σ^4)⁻¹) := by
      rw [←w3]; dsimp [a,b];ring
    _ ≤ _ := by
      unfold widthCost
      have h1 : 0 ≤ 4*D*e^2*((m⁻¹)^2*(σ^4)⁻¹) := by positivity
      have h2 : 0 ≤ 4*A*B*e^2*(m⁻¹*(σ^3)⁻¹) := by positivity
      linarith

end UV.RelativeSoft
