import UV.NeutralTipCoulombModes
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Removing a cap from the neutral one-pair Coulomb form at the quartic
radial tip. The estimate is uniform in the lifted spatial separation. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open MeasureTheory Filter Set Real UV.SectorPlane
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quartic Hardy estimate on the unit interval. A C¹ Hilbert-valued
profile needs the Dirichlet trace only at the outer endpoint. -/
theorem quartic_radial_hardy {ψ ψ' : ℝ→E} (h : ∀ r, HasDerivAt ψ (ψ' r) r)
    (hc : Continuous ψ') (wall : ψ 1=0) :
    (∫ r in (0:ℝ)..1, r^2*‖ψ r‖^2) ≤ (4/9:ℝ)*∫ r in (0:ℝ)..1, r^4*‖ψ' r‖^2 := by
  have c : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  let A := fun r : ℝ => r^2*‖ψ r‖^2
  let K := fun r : ℝ => r^4*‖ψ' r‖^2
  let D := fun r : ℝ => 3*r^2*‖ψ r‖^2+r^3*(2*⟪ψ r,ψ' r⟫)
  have ca : Continuous A := by dsimp [A]; fun_prop
  have ck : Continuous K := by dsimp [K]; fun_prop
  have cd : Continuous D := by dsimp [D]; fun_prop
  have der (r : ℝ) : HasDerivAt (fun s => s^3*‖ψ s‖^2) (D r) r := by
    convert ((hasDerivAt_pow 3 r).mul (h r).norm_sq) using 1
  have net := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun r _ => der r) (cd.intervalIntegrable _ _)
  simp only [wall,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,sub_zero] at net
  have le (r : ℝ) : (9/4:ℝ)*A r ≤ K r + (3/2:ℝ)*D r := by
    have hpos := sq_nonneg ‖((3/2:ℝ)*r) • ψ r + r^2 • ψ' r‖
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul] at hpos
    simp only [Real.norm_eq_abs,mul_pow,sq_abs] at hpos
    dsimp only [A,K,D]
    linarith only [hpos]
  have integ := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((ca.intervalIntegrable _ _).const_mul (9/4:ℝ))
    ((ck.intervalIntegrable _ _).add ((cd.intervalIntegrable _ _).const_mul (3/2:ℝ))) (fun r _ => le r)
  rw [intervalIntegral.integral_add (ck.intervalIntegrable _ _) ((cd.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,net,mul_zero,add_zero] at integ
  change _ ≤ (4/9:ℝ)*∫ r in (0:ℝ)..1, K r
  change (∫ r in (0:ℝ)..1, A r) ≤ _
  linarith only [integ]

/-- The error in the full Coulomb quadratic form is at most a constant
times 1/N times radial kinetic energy, for every positive cap N. -/
theorem neutral_coulomb_cap_form {V d N : ℝ} {δ : Fin 3→ℝ} (hd : 0<d)
    (hδ : ∀ i,d≤δ i) (hv : 0<V) (hN : 0<N) (z : ℝ→Spatial) (mz : Measurable z)
    {ψ ψ' : ℝ→E} (h : ∀ r, HasDerivAt ψ (ψ' r) r) (hc : Continuous ψ') (wall : ψ 1=0) :
    let C := 26/(V*d^3)
    let Q := fun r => r^4*‖ψ r‖^2*(coulombEnergy δ V r (z r)-min (coulombEnergy δ V r (z r)) N)
    IntegrableOn Q (Ioc 0 1) ∧
    (0 ≤ ∫ r in Ioc 0 1, Q r) ∧ (∫ r in Ioc 0 1, Q r) ≤
      (C^2/N)*(4/9:ℝ)*(∫ r in (0:ℝ)..1,r^4*‖ψ' r‖^2) := by
  intro C Q
  let A := fun r : ℝ => r^2*‖ψ r‖^2
  have c : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  have cpos : 0≤C := by dsimp [C]; positivity
  have nQ (r : ℝ) : 0≤Q r := mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left ..))
  have cap (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : Q r ≤ (C^2/N)*A r := by
    let v := coulombEnergy δ V r (z r)
    obtain ⟨_,vpos,top⟩ := coulomb_energy_bound hd hδ hv hr.1 (z r)
    have bd : r*v ≤ C := by
      rw [←le_div_iff₀' hr.1,div_eq_mul_inv]; exact top
    have err : N*(v-min v N) ≤ v^2 := by
      rcases le_total v N with hle|hle
      · rw [min_eq_left hle,sub_self,mul_zero]; exact sq_nonneg _
      · rw [min_eq_right hle]
        nlinarith only [sq_nonneg (v-N),mul_nonneg hN.le (sub_nonneg.mpr hle)]
    have sq := pow_le_pow_left₀ (mul_nonneg hr.1.le vpos) bd 2
    have re : r^2*(v-min v N)≤C^2/N := by
      apply (le_div_iff₀ hN).mpr
      nlinarith only [mul_le_mul_of_nonneg_left err (sq_nonneg r),sq]
    calc Q r = (r^2*(v-min v N))*A r := by dsimp [Q,A,v]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right re (by dsimp [A]; positivity)
  have maj : Continuous (fun r => (C^2/N)*A r) := by dsimp [A]; fun_prop
  have intM := (maj.integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)).mono_set Ioc_subset_Icc_self
  have me := (measurable_coulomb_energy δ V).comp (measurable_id.prodMk mz)
  have mQ : Measurable Q := by dsimp [Q]; fun_prop
  have intQ : IntegrableOn Q (Ioc 0 1) := intM.mono' mQ.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (Real.norm_of_nonneg (nQ r)).trans_le (cap r hr))
  refine ⟨intQ,integral_nonneg nQ,?_⟩
  have le := integral_mono_ae intQ intM ((ae_restrict_mem measurableSet_Ioc).mono cap)
  rw [integral_const_mul] at le
  apply le.trans
  rw [←intervalIntegral.integral_of_le zero_le_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (quartic_radial_hardy h hc wall) (by positivity)

end UV.NeutralTipMaxwell
