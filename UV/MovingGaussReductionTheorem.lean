import UV.MovingGaussCanonicalMomentum
import UV.MovingGaussCharacterTest

/-! The unreduced energy in this statement is obtained by differentiating
the actual longitudinal Gauss orbit, on the normalized cell, in both
quadratures of every nonzero reciprocal vector. Only the reduced side is
given the explicit Coulomb multiplier. -/
noncomputable section
open MeasureTheory Set
open scoped Topology InnerProductSpace
namespace UV.MovingGauss
open UV.SectorPlane

def cellGap (L : Fin 3 → ℝ) := min (2*Real.pi/L 0) (min (2*Real.pi/L 1) (2*Real.pi/L 2))

theorem cellGap_pos {L : Fin 3 → ℝ} (hL : ∀i,0<L i) : 0 < cellGap L := by
  simp only [cellGap,lt_min_iff]
  exact ⟨div_pos (mul_pos (by norm_num) Real.pi_pos) (hL 0), div_pos (mul_pos (by norm_num) Real.pi_pos) (hL 1),
    div_pos (mul_pos (by norm_num) Real.pi_pos) (hL 2)⟩

theorem cellGap_le (L : Fin 3 → ℝ) (i : Fin 3) : cellGap L ≤ 2*Real.pi/L i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Physical quadratures of the vector potential and the scalar gauge orbit
are related by the actual spatial directional derivative of the smooth
periodic representative. -/
theorem physical_longitudinal_primitive (L : Fin 3 → ℝ) (hL : ∀ i,0<L i) (k : NonzeroMode)
    (x v : Spatial) (w : ℂ) :
    let p := orderedTorusMomentum (reciprocalSpacing L) k.val
    HasDerivAt (fun t : ℝ => (physicalQuadrature L hL k (Complex.I*w/(‖p‖:ℂ))).val (x+t • v))
      (⟪‖p‖⁻¹ • p,v⟫_ℝ * (physicalQuadrature L hL k w).val x) 0 := by
  intro p
  simp only [physicalQuadrature_apply]
  exact longitudinal_primitive (cellGap_pos hL |>.trans_le (ordered_torus_gap (cellGap_pos hL) (cellGap_le L) k.property)) x v w

variable {Y C B Z : Type*} [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace B] [MeasurableSpace Z]

theorem physical_gauss_hamiltonian_reduction (O : Occupied C) (L : Fin 3 → ℝ) (hL : ∀ i,0<L i)
    {a : Y → ℝ} (hm : Measurable a) (hpos : ∀ y,0<a y) (A : NormalChart Y)
    (ha : ∀ i y, DifferentiableAt ℝ (fun t => a (A.curve i y t)) 0) (e : ℝ) (χ : smoothGauge L)
    (m : Measure (Y×C)) (n : Measure B) [SFinite n]
    (S : Submodule ℂ (Lp ℂ 2 n × Lp ℂ 2 n)) (onsite : (Y×C)×B → ℝ)
    {η : Measure Z} (H : HopIncidence η (m.prod n)) (K : Z → ℂ) (w : Fin 2 → (Y×C)×B → ℝ)
    (core : Set (((Y×C)×B) → ℂ))
    (hcore : ∀ f ∈ core, ∀ i x, DifferentiableAt ℝ (fun t => f ((chargedNormalChart A).curve i x t)) 0)
    (u v : Lp ℂ 2 (m.prod n)) :
    let δ := fun i => 2*Real.pi/L i
    let c := O.orbitPhase δ a e (torusGaugeCoefficients L δ χ)
    let P := c ∘ Prod.fst (β:=B)
    let V := ∏ i, L i
    let hP := (O.phase_measurable (cellGap_pos hL) (cellGap_le L) hm hpos e (torusGaugeCoefficients L δ χ)).comp
      (measurable_fst (β:=B))
    (phaseUnitary hP u,phaseUnitary hP v) ∈ transitionGraph
      (closure (coreGraph (chargedNormalChart A) ((fun f x => phase (P x)*f x) '' core) w P)) S H
      (dressedAmplitude H P K) (fun x => onsite x + O.canonicalEnergy L (cellGap_pos hL) (cellGap_le L) hpos e V (physicalQuadrature L hL) x.1) ↔
    (u,v) ∈ transitionGraph (closure (coreGraph (chargedNormalChart A) core w (fun _ => 0))) S H K
      (fun x => onsite x + O.coulomb δ a e V x.1) := by
  intro δ c P V hP
  have hV : 0 < V := Finset.prod_pos fun i _ => hL i
  have he (x : Y×C) := orbit_longitudinal_energy_eq O L (cellGap_pos hL) (cellGap_le L) hV hpos e x (physicalQuadrature L hL)
    (fun k z y => poisson_quadrature L hL k z y _)
  simp_rw [he]
  exact constitutive_gauss_transition_reduction O (cellGap_pos hL) (cellGap_le L) hm hpos A ha e V
    (torusGaugeCoefficients L δ χ) m n S onsite H K w core hcore u v

end UV.MovingGauss
