import UV.HeatLinkChiralPairs

/-! The paired product on the torus, with the exact squared
Hilbert–Schmidt majorant obtained by periodizing the norm. The
limit of the two independent chiral sections uses the same product
even if the two section bases are unrelated to its singular vectors. -/
noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkDeterminant
open scoped ENNReal Topology
namespace UV.HeatLinkMarks
variable (b : NormalReciprocalBasis)

def periodSquare (a : ℝ) :=
  ∫⁻ x, ∫⁻ y, (liftEnvelope b a (y-x))^2 ∂cellVolume b ∂cellVolume b

theorem periodSquare_finite {a : ℝ} (ha : 0<a) : periodSquare b a ≠ ∞ := by
  obtain ⟨D,_,hD⟩ := uniform_lift_sum b ha
  have hb (z : OSFourSpace) : liftEnvelope b a z ≤ ENNReal.ofReal D := by
    rw [liftEnvelope,←ENNReal.ofReal_tsum_of_nonneg _ (hD z).1]
    · exact ENNReal.ofReal_le_ofReal (hD z).2
    intro i
    exact div_nonneg (mul_nonneg (norm_nonneg _) (density_pos ha _).le) (sq_nonneg _)
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono (μ:=cellVolume b) (fun x => lintegral_mono
    (μ:=cellVolume b) (fun y => pow_le_pow_left' (hb (y-x)) 2)))
  simp only [lintegral_const]
  finiteness

variable {b} {a m : ℝ} {A : OSFourSpace → OSFourSpace} {I J : Type}
theorem fixed_column_bound (ha : 0<a) (hm : 0<m) (e : ℝ)
    (hA : Continuous A) (hper : LatticePeriodic b A)
    (d : HilbertBasis I ℂ (ChiralSpace b)) :
    (∑' i, ‖hopping false b ha e m hA (d i)‖^2) ≤ (periodSquare b a).toReal / (2*m^2) := by
  haveI := chiral_index_countable d
  let x := ∑' i, ‖hopping false b ha e m hA (d i)‖^2
  have hx : 0≤x := tsum_nonneg (fun _ => sq_nonneg _)
  have hcost := (columns_cost (chiralVolume b) (chiralKernel false b ha e m hA) d).trans (section_cost ha e m hA false)
  have hbound : (2:ℝ≥0∞)*ENNReal.ofReal x ≤ ‖(m:ℂ)⁻¹‖ₑ^2 * periodSquare b a := by
    change 2*ENNReal.ofReal (∑' i, ‖SlabKernel.operator _ _ (d i)‖^2) ≤ _
    rw [hcost,mul_left_comm,integrated_half ha e hA hper]
    exact mul_le_mul_left' (lintegral_mono fun x => lintegral_mono fun y =>
      pow_le_pow_left' (phased_spin_le (b:=b) ha (fun k z => chordPhase e A x ((k:OSFourSpace)+z))
        (fun _ _ => chordPhase_norm ..) (y-x)) 2) _
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (periodSquare_finite b ha)) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hx,ENNReal.toReal_mul,ENNReal.toReal_pow,
    toReal_enorm,norm_inv,Complex.norm_real,Real.norm_of_nonneg hm.le] at hr
  change x ≤ _
  exact (show x ≤ ((m⁻¹)^2*(periodSquare b a).toReal)/2 by linarith only [hr]).trans_eq (by ring)

variable [DecidableEq I] [DecidableEq J]
theorem fixed_vacuum_bounds (ha : 0<a) (hm : 0<m) (e : ℝ)
    (hA : Continuous A) (hper : LatticePeriodic b A) (d : HilbertBasis I ℂ (ChiralSpace b)) :
    let Z := chiralVacuum (fun i => hopping false b ha e m hA (d i))
    1 ≤ Z ∧ Z ≤ exp ((periodSquare b a).toReal/(2*m^2)) := by
  obtain ⟨_,hl,hu⟩ := chiral_vacuum_bounds (fun i => hopping false b ha e m hA (d i))
    (SlabKernel.operator_square_columns _ _ _)
  exact ⟨hl,hu.trans (exp_le_exp.mpr (fixed_column_bound ha hm e hA hper d))⟩

theorem paired_determinant (ha : 0<a) (hm : 0<m) (e : ℝ)
    (hA : Continuous A) (hper : LatticePeriodic b A)
    (d : HilbertBasis I ℂ (ChiralSpace b)) (d' : HilbertBasis J ℂ (ChiralSpace b)) :
    let L := hopping true b ha e m hA
    let U := hopping false b ha e m hA
    let Z := chiralVacuum (fun i => U (d i))
    (1≤Z ∧ Z ≤ exp ((periodSquare b a).toReal/(2*m^2))) ∧
    Tendsto (fun st : Finset I × Finset J =>
      (Matrix.fromBlocks 1 (schurBetween d d' st.1 st.2 L) (schurBetween d' d st.2 st.1 U) 1).det)
      atTop (𝓝 (Z:ℂ)) ∧
    ∃ (K : Type) (f : HilbertBasis K ℂ (ChiralSpace b)),
      (∀ i, U.adjoint (U (f i)) = ((‖U (f i)‖^2 : ℝ):ℂ) • f i) ∧
      HasProd (fun i : {i // 0 < ‖U (f i)‖} => 1 + (m * ‖U (f i)‖)^2 / m^2) Z := by
  classical
  intro L U Z
  have hs : Summable (fun i => ‖U (d i)‖^2) := SlabKernel.operator_square_columns _ _ _
  refine ⟨fixed_vacuum_bounds ha hm e hA hper d,?_,?_⟩
  · rw [show L = -U.adjoint from hopping_adjoints ha e m hA hper]
    exact (chiral_sections d d' U hs).2.2
  obtain ⟨K,f,hf⟩ := singular_basis d U hs
  have hs' : Summable (fun i => ‖U (f i)‖^2) := SlabKernel.operator_square_columns _ _ _
  refine ⟨K,f,hf,?_⟩
  rw [show Z = chiralVacuum (fun i => U (f i)) from chiral_basis_independent d f U hs hs']
  exact positive_product f U hm hs' hf

end UV.HeatLinkMarks
