import UV.NeutralTipCoulombModes
import UV.NeutralTipMaxwellCharge
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Comparison of neutral Maxwell and Gauss sums for full-rank spatial
reciprocal lattices. The dual linear map transports the chord in the
Fourier phase. Norm comparison only changes the radial multipliers. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open UV.SectorPlane Real MeasureTheory Set Filter
open scoped RealInnerProductSpace

abbrev ReciprocalCoordinates := Spatial ≃L[ℝ] Spatial

def latticeMomentum (A : ReciprocalCoordinates) (k : OrderedHopWinding) : Spatial :=
  A (orderedTorusMomentum (fun _ => 1) k)

def comparisonChord (A : ReciprocalCoordinates) (d : ℝ) (z : Spatial) : Spatial :=
  d⁻¹ • A.toContinuousLinearMap.adjoint z

def latticeWeight (A : ReciprocalCoordinates) (n : ℕ) (r : ℝ) (k : OrderedHopWinding) : ℝ :=
  if k=0 then 0 else exp (-(2*r*‖latticeMomentum A k‖))/‖latticeMomentum A k‖^n

def latticeScalarMode (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :=
  latticeWeight A 1 r k * ‖z‖^2 * ‖segment ⟪latticeMomentum A k,z⟫‖^2

def latticeTransverseMode (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :=
  latticeWeight A 1 r k * ‖transverse (latticeMomentum A k) z‖^2 * ‖segment ⟪latticeMomentum A k,z⟫‖^2

def latticeEndpointMode (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :=
  latticeWeight A 3 r k * (1-cos ⟪latticeMomentum A k,z⟫)

def latticeCoulombMode (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :=
  latticeWeight A 2 r k * (1-cos ⟪latticeMomentum A k,z⟫)

def latticeVariance (A : ReciprocalCoordinates) (V r : ℝ) (z : Spatial) :=
  (∑' k,latticeTransverseMode A r z k)/(2*V)

def latticeCoulomb (A : ReciprocalCoordinates) (V r : ℝ) (z : Spatial) :=
  (∑' k,latticeCoulombMode A r z k)/V

private theorem lattice_spacing (A : ReciprocalCoordinates) :
    ∃ d D : ℝ, 0<d ∧ 0<D ∧ ∀ x : Spatial, d*‖x‖≤‖A x‖ ∧ ‖A x‖≤D*‖x‖ := by
  let C := max 1 ‖A.symm.toContinuousLinearMap‖
  let D := max 1 ‖A.toContinuousLinearMap‖
  have hC : 0<C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C⁻¹,D,inv_pos.mpr hC,zero_lt_one.trans_le (le_max_left ..),fun x => ⟨?_,?_⟩⟩
  · rw [inv_mul_eq_div,div_le_iff₀ hC,mul_comm ‖A x‖ C]
    calc
      ‖x‖ = ‖A.symm.toContinuousLinearMap (A x)‖ := by simp
      _ ≤ ‖A.symm.toContinuousLinearMap‖*‖A x‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  · exact (A.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

private theorem unit_momentum_ne {k : OrderedHopWinding} (hk : k≠0) :
    orderedTorusMomentum (fun _ => 1) k≠0 := by
  have h := ordered_torus_gap zero_lt_one (δ:=fun _ => 1) (fun _ => le_rfl) hk
  exact norm_ne_zero_iff.mp ((zero_lt_one.trans_le h).ne')

private theorem cubic_momentum (d : ℝ) (k : OrderedHopWinding) :
    orderedTorusMomentum (fun _ => d) k=d • orderedTorusMomentum (fun _ => 1) k := by
  ext i
  simp [orderedTorusMomentum,PiLp.smul_apply]

/-- The phase uses the physical vector and the true dual change of coordinates. -/
theorem lattice_phase_comparison (A : ReciprocalCoordinates) {d : ℝ} (hd : 0<d)
    (k : OrderedHopWinding) (z : Spatial) :
    ⟪orderedTorusMomentum (fun _ => d) k,comparisonChord A d z⟫=⟪latticeMomentum A k,z⟫ := by
  rw [cubic_momentum,comparisonChord,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
    mul_inv_cancel₀ hd.ne',one_mul,latticeMomentum]
  exact A.toContinuousLinearMap.adjoint_inner_right _ _

private theorem dual_chord_bounds (A : ReciprocalCoordinates) {d : ℝ} (hd : 0<d) :
    ∃ m M : ℝ, 0<m ∧ 0<M ∧ ∀ z : Spatial, m*‖z‖≤‖comparisonChord A d z‖ ∧
      ‖comparisonChord A d z‖≤M*‖z‖ := by
  let B := A.toContinuousLinearMap.adjoint
  let C := A.symm.toContinuousLinearMap.adjoint
  let m := (d * max 1 ‖C‖)⁻¹
  let M := d⁻¹*max 1 ‖B‖
  have c0 : 0<max 1 ‖C‖ := zero_lt_one.trans_le (le_max_left ..)
  have b0 : 0<max 1 ‖B‖ := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨m,M,inv_pos.mpr (mul_pos hd c0),mul_pos (inv_pos.mpr hd) b0,fun z => ⟨?_,?_⟩⟩
  have id : C (B z)=z := by
    change (C.comp B) z=z
    rw [show C.comp B=(1:Spatial→L[ℝ]Spatial) from ?_,ContinuousLinearMap.one_apply]
    dsimp [C,B]
    rw [←ContinuousLinearMap.adjoint_comp]
    have h : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap = (1:Spatial→L[ℝ]Spatial) := by ext x; simp
    rw [h,←ContinuousLinearMap.star_eq_adjoint,star_one]
  have bound : ‖z‖≤max 1 ‖C‖*‖B z‖ :=
    calc ‖z‖ = ‖C (B z)‖ := congrArg norm id.symm
         _ ≤ ‖C‖*‖B z‖ := C.le_opNorm _
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  · rw [comparisonChord,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    change (d * max 1 ‖C‖)⁻¹*‖z‖≤d⁻¹*‖B z‖
    rw [mul_inv, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
    rwa [inv_mul_eq_div,div_le_iff₀ c0,mul_comm]
  · rw [comparisonChord,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    change d⁻¹*‖B z‖≤(d⁻¹*max 1 ‖B‖)*‖z‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))) (inv_nonneg.mpr hd.le)

private theorem radial_multiplier_mono {r a b : ℝ} (hr : 0<r) (ha : 0<a) (h : a≤b) (n : ℕ) :
    exp (-(2*r*b))/b^n ≤ exp (-(2*r*a))/a^n := by
  apply div_le_div₀ (exp_pos _).le _ (pow_pos ha n) (pow_le_pow_left₀ ha.le h n)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h (by positivity)))

private def cubicWeight (n : ℕ) (d r : ℝ) (k : OrderedHopWinding) :=
  if k=0 then 0 else exp (-(2*r*‖orderedTorusMomentum (fun _ => d) k‖))/
    ‖orderedTorusMomentum (fun _ => d) k‖^n

private theorem lattice_weight_compare (A : ReciprocalCoordinates) {d r : ℝ} (hd : 0<d) (hr : 0<r)
    (n : ℕ) (k : OrderedHopWinding) :
    (d*‖orderedTorusMomentum (fun _ => 1) k‖≤‖latticeMomentum A k‖ →
      latticeWeight A n r k≤cubicWeight n d r k) ∧
    (‖latticeMomentum A k‖≤d*‖orderedTorusMomentum (fun _ => 1) k‖ →
      cubicWeight n d r k≤latticeWeight A n r k) := by
  by_cases hk : k=0
  · simp [hk,latticeWeight,cubicWeight]
  have hp : 0<‖latticeMomentum A k‖ := norm_pos_iff.mpr (A.map_ne_zero_iff.mpr (unit_momentum_ne hk))
  have hq : 0<‖orderedTorusMomentum (fun _ => d) k‖ :=
    hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) hk)
  simp only [latticeWeight,cubicWeight,if_neg hk]
  have eqn : ‖orderedTorusMomentum (fun _ => d) k‖ = d*‖orderedTorusMomentum (fun _ => 1) k‖ := by
    rw [cubic_momentum,norm_smul,Real.norm_of_nonneg hd.le]
  exact ⟨fun h => radial_multiplier_mono hr hq (eqn.symm ▸ h) n,
    fun h => radial_multiplier_mono hr hp (eqn.symm ▸ h) n⟩

theorem lattice_weight_nonneg (A : ReciprocalCoordinates) (n : ℕ) (r : ℝ) (k : OrderedHopWinding) :
    0≤latticeWeight A n r k := by unfold latticeWeight; split <;> positivity

private theorem scalar_mode_compare (A : ReciprocalCoordinates) {d r : ℝ} (hd : 0<d) (hr : 0<r)
    (z : Spatial) (k : OrderedHopWinding) {m M : ℝ} (hm : 0<m) (hM : 0<M)
    (lo : m*‖z‖≤‖comparisonChord A d z‖) (hi : ‖comparisonChord A d z‖≤M*‖z‖) :
    (d*‖orderedTorusMomentum (fun _ => 1) k‖≤‖latticeMomentum A k‖ →
      latticeScalarMode A r z k≤m⁻¹^2*scalarTerm (fun _ => d) r (comparisonChord A d z) k) ∧
    (‖latticeMomentum A k‖≤d*‖orderedTorusMomentum (fun _ => 1) k‖ →
      M⁻¹^2*scalarTerm (fun _ => d) r (comparisonChord A d z) k≤latticeScalarMode A r z k) := by
  let z' := comparisonChord A d z
  have hd1 : cubicWeight 1 d r k=weight (fun _ => d) r k := by simp only [cubicWeight,weight,pow_one]
  rw [latticeScalarMode,scalarTerm,lattice_phase_comparison A hd]
  have lo' : ‖z‖≤m⁻¹*‖z'‖ := by
    rw [inv_mul_eq_div,le_div_iff₀ hm,mul_comm]; exact lo
  have hi' : M⁻¹*‖z'‖≤‖z‖ := by
    rw [inv_mul_eq_div,div_le_iff₀ hM,mul_comm]; exact hi
  have b := lattice_weight_compare A hd hr 1 k
  constructor
  · intro h
    have main := mul_le_mul ((b.1 h).trans_eq hd1) (pow_le_pow_left₀ (norm_nonneg _) lo' 2)
      (sq_nonneg _) (weight_nonneg _ _ _)
    apply (mul_le_mul_of_nonneg_right main (sq_nonneg _)).trans_eq
    rw [mul_pow]; ring
  · intro h
    have main := mul_le_mul (hd1.symm.le.trans (b.2 h))
      (pow_le_pow_left₀ (by positivity) hi' 2) (by positivity) (lattice_weight_nonneg A 1 r k)
    apply Eq.trans_le _ (mul_le_mul_of_nonneg_right main (sq_nonneg _))
    rw [mul_pow]; ring

private theorem endpoint_mode_compare (A : ReciprocalCoordinates) {d r : ℝ} (hd : 0<d) (hr : 0<r)
    (z : Spatial) (k : OrderedHopWinding) (hdP : d*‖orderedTorusMomentum (fun _ => 1) k‖≤‖latticeMomentum A k‖) :
    latticeEndpointMode A r z k ≤ endpointTerm (fun _ => d) r (comparisonChord A d z) k := by
  have cmp := (lattice_weight_compare A hd hr 3 k).1 hdP
  rw [latticeEndpointMode,←lattice_phase_comparison A hd]
  apply (mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr (cos_le_one _))).trans_eq
  by_cases hk : k=0
  · simp [hk,cubicWeight,endpointTerm]
  · simp [hk,cubicWeight,endpointTerm]; ring

private theorem coulomb_mode_compare (A : ReciprocalCoordinates) {d r : ℝ} (hd : 0<d) (hr : 0<r)
    (z : Spatial) (k : OrderedHopWinding) (hdP : d*‖orderedTorusMomentum (fun _ => 1) k‖≤‖latticeMomentum A k‖) :
    latticeCoulombMode A r z k ≤ coulombMode (fun _ => d) r (comparisonChord A d z) k := by
  have cmp := (lattice_weight_compare A hd hr 2 k).1 hdP
  rw [latticeCoulombMode,←lattice_phase_comparison A hd]
  apply (mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr (cos_le_one _))).trans_eq
  by_cases hk : k=0
  · simp [hk,cubicWeight,coulombMode]
  · simp [hk,cubicWeight,coulombMode]; ring

private theorem lattice_mode_subtraction (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    latticeScalarMode A r z k = latticeTransverseMode A r z k + 2*latticeEndpointMode A r z k := by
  by_cases hk : k=0
  · simp [latticeScalarMode,latticeTransverseMode,latticeEndpointMode,latticeWeight,hk]
  let p := latticeMomentum A k
  have ne : p≠0 := A.map_ne_zero_iff.mpr (unit_momentum_ne hk)
  have q := segment_endpoint_identity ⟪p,z⟫
  simp only [latticeScalarMode,latticeTransverseMode,latticeEndpointMode,latticeWeight,if_neg hk,←show p=latticeMomentum A k from rfl]
  rw [transverse_sq p z ne]
  simp only [direction,real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr ne]
  linear_combination q


theorem lattice_transverse_nonneg (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0≤latticeTransverseMode A r z k :=
  mul_nonneg (mul_nonneg (lattice_weight_nonneg A 1 r k) (sq_nonneg _)) (sq_nonneg _)

private theorem lattice_endpoint_nonneg (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0≤latticeEndpointMode A r z k :=
  mul_nonneg (lattice_weight_nonneg A 3 r k) (sub_nonneg.mpr (cos_le_one _))

private theorem lattice_coulomb_nonneg (A : ReciprocalCoordinates) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0≤latticeCoulombMode A r z k :=
  mul_nonneg (lattice_weight_nonneg A 2 r k) (sub_nonneg.mpr (cos_le_one _))

/-- Comparison in the two cubic tori applies to the *scalar* variance.
The exact projection identity keeps the physical transverse covariance
and controls its difference by the longitudinal endpoint term. -/
theorem lattice_variance_comparison (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) :
    ∃ d D U L Q : ℝ, 0<d ∧ 0<D ∧ 0<U ∧ 0<L ∧ 0≤Q ∧
    ∀ {r : ℝ}, 0<r → ∀ z : Spatial,
      Summable (latticeTransverseMode A r z) ∧
      0≤latticeVariance A V r z ∧
      latticeVariance A V r z ≤ U*scalarVariance (fun _ => d) ((2*π/d)^3) r (comparisonChord A d z) ∧
      L*scalarVariance (fun _ => D) ((2*π/D)^3) r (comparisonChord A D z) ≤
        latticeVariance A V r z + Q*(-log (1-exp (-(2*r*d)))) := by
  obtain ⟨d,D,hd,hD,spacing⟩ := lattice_spacing A
  obtain ⟨m₁,M₁,hm₁,hM₁,short⟩ := dual_chord_bounds A hd
  obtain ⟨m₂,M₂,hm₂,hM₂,long⟩ := dual_chord_bounds A hD
  let Vd := (2*π/d)^3
  let VD := (2*π/D)^3
  let U := m₁⁻¹^2*Vd/V
  let L := M₂⁻¹^2*VD/V
  let Q := (52/d^3)/V
  have vd : 0<Vd := by dsimp [Vd]; positivity
  have vD : 0<VD := by dsimp [VD]; positivity
  refine ⟨d,D,U,L,Q,hd,hD,by dsimp [U]; positivity,by dsimp [L]; positivity,by dsimp [Q]; positivity,?_⟩
  intro r hr z
  have up (k) := (scalar_mode_compare A hd hr z k hm₁ hM₁ (short z).1 (short z).2).1 (spacing _).1
  have low (k) := (scalar_mode_compare A hD hr z k hm₂ hM₂ (long z).1 (long z).2).2 (spacing _).2
  have cub1 := torus_projection_identity hd (fun _ => le_rfl) hr vd (comparisonChord A d z)
  have cub2 := torus_projection_identity hD (fun _ => le_rfl) hr vD (comparisonChord A D z)
  have ns (k) : 0≤latticeScalarMode A r z k :=
    mul_nonneg (mul_nonneg (lattice_weight_nonneg A 1 r k) (sq_nonneg _)) (sq_nonneg _)
  have sS := Summable.of_nonneg_of_le ns up (cub1.1.mul_left (m₁⁻¹^2))
  have sE := Summable.of_nonneg_of_le (lattice_endpoint_nonneg A r z)
    (fun k => endpoint_mode_compare A hd hr z k (spacing _).1) cub1.2.2.1
  have subtr (k) := lattice_mode_subtraction A r z k
  have sW := Summable.of_nonneg_of_le (lattice_transverse_nonneg A r z) (fun k => by
    rw [subtr]; linarith only [lattice_endpoint_nonneg A r z k]) sS
  have eqn : ∑' k,latticeScalarMode A r z k = (∑' k,latticeTransverseMode A r z k)+2*(∑' k,latticeEndpointMode A r z k) := by
    simp_rw [subtr]
    rw [Summable.tsum_add sW (sE.mul_left 2),tsum_mul_left]
  have top := sS.tsum_le_tsum up (cub1.1.mul_left (m₁⁻¹^2))
  have bot := (cub2.1.mul_left (M₂⁻¹^2)).tsum_le_tsum low sS
  have ep := (sE.tsum_le_tsum (fun k => endpoint_mode_compare A hd hr z k (spacing _).1) cub1.2.2.1).trans
    (endpoint_log_exact hd (fun _ => le_rfl) hr _)
  rw [tsum_mul_left,eqn] at top
  rw [tsum_mul_left,eqn] at bot
  have nonneg : 0≤(∑' k,latticeEndpointMode A r z k) := tsum_nonneg (lattice_endpoint_nonneg A r z)
  have full : 0<2*V := by positivity
  refine ⟨sW,div_nonneg (tsum_nonneg (lattice_transverse_nonneg A r z)) full.le,?_,?_⟩
  · unfold latticeVariance scalarVariance
    have e : U*((∑' k,scalarTerm (fun _ => d) r (comparisonChord A d z) k)/(2*Vd)) =
        (m₁⁻¹^2*(∑' k,scalarTerm (fun _ => d) r (comparisonChord A d z) k))/(2*V) := by dsimp [U]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith only [top,nonneg]) full.le
  · unfold scalarVariance latticeVariance
    have e : L*((∑' k,scalarTerm (fun _ => D) r (comparisonChord A D z) k)/(2*VD)) =
        (M₂⁻¹^2*(∑' k,scalarTerm (fun _ => D) r (comparisonChord A D z) k))/(2*V) := by dsimp [L]; field_simp
    rw [e]
    have eq : Q*(-log (1-exp (-(2*r*d))))*(2*V) = 2*((52/d^3)*(-log (1-exp (-(2*r*d))))) := by
      dsimp [Q]; field_simp
    conv_rhs => rw [←mul_div_cancel_right₀ (Q * _) full.ne',eq,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [bot,ep]) full.le

/-- The uniform Coulomb envelope is finite for the full reciprocal lattice
and independent of separation, including all lifted chords. -/
theorem lattice_coulomb_bound (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) :
    ∃ C : ℝ, 0<C ∧ ∀ {r : ℝ}, 0<r → ∀ z : Spatial,
      Summable (latticeCoulombMode A r z) ∧ 0≤latticeCoulomb A V r z ∧ latticeCoulomb A V r z≤C*r⁻¹ := by
  obtain ⟨d,_,hd,_,spacing⟩ := lattice_spacing A
  refine ⟨26/(V*d^3),by positivity,?_⟩
  intro r hr z
  have cub := coulomb_energy_bound hd (fun _ => le_rfl) hV hr (comparisonChord A d z)
  have bound k := coulomb_mode_compare A hd hr z k (spacing _).1
  have sm := Summable.of_nonneg_of_le (lattice_coulomb_nonneg A r z) bound cub.1
  exact ⟨sm,div_nonneg (tsum_nonneg (lattice_coulomb_nonneg A r z)) hV.le,
    (div_le_div_of_nonneg_right (sm.tsum_le_tsum bound cub.1) hV.le).trans cub.2.2⟩

/-- The series uses all modes on the same lattice for every displacement
and depth. Values outside the physical positive interval are zero. -/
def latticeHeatChord (A : ReciprocalCoordinates) (V r : ℝ) (y : Spatial) :=
  if r∈Ioc (0:ℝ) 1 then latticeVariance A V r (sqrt r • y)/2 else 0

theorem lattice_heat_chord_nonneg (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) (r : ℝ) (y : Spatial) :
    0≤latticeHeatChord A V r y := by
  unfold latticeHeatChord latticeVariance
  split
  · exact div_nonneg (div_nonneg (tsum_nonneg (lattice_transverse_nonneg A r (sqrt r • y))) (by positivity)) (by norm_num)
  · exact le_rfl

theorem lattice_heat_chord_measurable (A : ReciprocalCoordinates) (V : ℝ) :
    Measurable (Function.uncurry (latticeHeatChord A V)) := by
  let f := fun (k : OrderedHopWinding) (p : ℝ × Spatial) =>
    if p.1∈Ioc (0:ℝ) 1 then latticeTransverseMode A p.1 ((sqrt p.1) • p.2) k else 0
  have seg : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  have m (k) : Measurable (f k) := by
    apply Measurable.ite (measurableSet_Ioc.preimage measurable_fst) _ measurable_const
    by_cases hk : k=0
    · simp only [latticeTransverseMode,latticeWeight,if_pos hk,zero_mul]
      exact measurable_const
    · simp only [latticeTransverseMode,latticeWeight,if_neg hk,transverse]; fun_prop
  have e (p : ℝ×Spatial) : Summable (fun k => f k p) := by
    by_cases h : p.1∈Ioc (0:ℝ) 1
    · simp only [f,if_pos h]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,cmp⟩ := lattice_variance_comparison A (V:=1) zero_lt_one
      exact (cmp h.1 _).1
    · simp only [f,if_neg h,summable_zero]
  have sum : Measurable (fun p => ∑' k,f k p) :=
    measurable_of_tendsto_metrizable' atTop (fun I : Finset OrderedHopWinding =>
      Finset.measurable_sum I (fun k _ => m k)) (tendsto_pi_nhds.mpr (fun p => (e p).hasSum))
  convert (sum.div_const (2*V)).div_const 2 using 1
  funext p
  by_cases h : p.1∈Ioc (0:ℝ) 1 <;> simp only [Function.uncurry,latticeHeatChord,latticeVariance,f,h,↓reduceIte,tsum_zero,zero_div]

end UV.NeutralTipMaxwell
