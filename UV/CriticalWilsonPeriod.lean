import UV.CriticalWilsonGaussian

/-! The periodized majorant has L¹ mass σ⁻¹ and L∞ cost O(σ⁻⁵). This gives the uniform σ⁻⁶ bound for its squared norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable (b:NormalReciprocalBasis)

def coat (σ:ℝ) (z:V):= ∑' k:NormalReciprocalLattice b, ENNReal.ofReal (shell σ ((k:V)+z))

theorem coat_sup :
    ∃ C:ℝ,0≤C ∧ ∀ {σ:ℝ}, 0<σ → σ≤1 → ∀ z, coat b σ z ≤ ENNReal.ofReal (C/σ^5):=by
  obtain ⟨B,hB,H⟩ := normal_lattice_exponential_shifts b (a := 1) zero_lt_one
  let E:=exp 16/(4*π*4^2)^2
  have he:0<E:=by unfold E;positivity
  refine ⟨E*B,by positivity,?_⟩
  intro σ hs h1 z
  let g := fun k : V => exp (-1*‖k+z‖)
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hi : Integrable (fun k : NormalReciprocalLattice b => g k) Measure.count :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp (H z).1
  have hsum := integrable_count_iff.mp hi
  have hg (k : NormalReciprocalLattice b) : ‖g k‖=g k := Real.norm_of_nonneg (exp_pos _).le
  simp_rw [hg] at hsum
  have hpt (k : NormalReciprocalLattice b) : shell σ ((k:V)+z) ≤ (E/σ^5)*g k := by
    let x:=‖(k:V)+z‖
    have a: -x^2/(4*(4*σ)^2) ≤ 16 + -1*x :=by
      apply le_trans (b:=-x^2/(4*(4:ℝ)^2))
      · rw [neg_div,neg_div,neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by nlinarith [pow_le_one₀ hs.le h1 (n:=2)])
      · nlinarith [sq_nonneg (x-32)]
    rw [shell,density_eq]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (exp_le_exp.mpr a) (sq_nonneg _)) (inv_pos.mpr hs).le).trans_eq
    rw [exp_add]
    unfold E g
    dsimp only [x]
    field_simp
  have hs₀:=(hsum.mul_left (E/σ^5)).of_nonneg_of_le (fun k=>(shell_pos hs _).le) hpt
  rw [coat,←ENNReal.ofReal_tsum_of_nonneg (fun k=>(shell_pos hs _).le) hs₀]
  apply ENNReal.ofReal_le_ofReal
  apply (hs₀.tsum_le_tsum hpt (hsum.mul_left _)).trans
  rw [tsum_mul_left]
  have hbase := integral_countable' hi
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] at hbase
  rw [←hbase]
  apply (mul_le_mul_of_nonneg_left
    ((integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable).symm.trans_le (H z).2)
      (by positivity:E/σ^5≥0)).trans_eq
  ring

theorem coat_square :
    ∃ C:ℝ,0≤C ∧ ∀ {σ:ℝ}, 0<σ → σ≤1 → ∀ x:V,
      (∫⁻ y, coat b σ (y-x)^2 ∂cellVolume b) ≤ ENNReal.ofReal (C/σ^6):=by
  obtain ⟨C,hC,H⟩:=coat_sup b
  refine ⟨C,hC,?_⟩
  intro σ hs h1 x
  have l:(∫⁻ y, coat b σ (y-x) ∂cellVolume b)=ENNReal.ofReal σ⁻¹:=by
    apply (unfold_lifts b (fun z=>ENNReal.ofReal (shell σ z)) _ x).trans (shell_unit hs)
    simp only [shell,density_eq]
    fun_prop
  apply (lintegral_mono (fun y=>show coat b σ (y-x)^2≤ENNReal.ofReal (C/σ^5)*coat b σ (y-x)
    from by rw [sq];exact mul_le_mul_right' (H hs h1 _) _)).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,l,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


end UV.CriticalWilson
