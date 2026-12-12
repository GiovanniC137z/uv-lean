import UV.RelativeChordConstantDeterminant
import UV.ContinueRelativeSoftConstantField

/-! The ordinary Wilson determinant on a finite cubic torus along a
constant field in an actual unit direction of the locked sector plane. -/
noncomputable section
namespace UV.RelativeSoft
open Filter Set Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology

private theorem soft_log_difference {m : ℝ} (hm : 0<m) (p q : EuclideanPlaneMomentum) :
    ‖softLog m p-softLog m q‖ ≤ (2/m)*‖p-q‖ := by
  have pos (k : EuclideanPlaneMomentum) : 0<m^2+‖k‖^2 := by positivity
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (s:=univ) (x:=q) (y:=p)
    (fun k _ => (soft_log_hasFDerivAt m k (pos k).ne').differentiableAt)
    (fun k _ => ?_) convex_univ (mem_univ _) (mem_univ _)
  rw [(soft_log_hasFDerivAt m k (pos k).ne').fderiv,innerSL_apply_norm,softLogGradient,norm_smul,
    Real.norm_of_nonneg (by positivity : 0≤4/(m^2+‖k‖^2))]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (pos k) hm]
  nlinarith only [sq_nonneg (m-‖k‖)]

private theorem chord_symbol (σ : ℝ) (p : EuclideanPlaneMomentum) :
    compressedCliffordVertex (heatSectorCoordinates (softChord σ p))=kinetic σ (heatSectorCoordinates p) := by
  simp only [softChord,map_smul,kinetic,heatSectorCoordinates.norm_map]

private theorem mode_det {m : ℝ} (hm : 0<m) (e σ t : ℝ) (p : EuclideanPlaneMomentum) (u : ConeUnitDirection) :
    let q := heatSectorCoordinates p
    let A := t • heatSectorCoordinates u.val
    let Y := kinetic σ (q+e • A)-kinetic σ q
    (1+Y*freeDiracPropagator m q).det = (exp (constantFieldDensity e m σ p u t):ℂ) := by
  intro q A Y
  let v := p+softChord σ (p+(e*t) • u.val)-softChord σ p
  have mat : (1+Y*freeDiracPropagator m q)*freeDiracSymbol m q=freeDiracSymbol m (heatSectorCoordinates v) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,freeDiracPropagator_mul_symbol hm,Matrix.mul_one]
    change compressedCliffordVertex q+(m:ℂ) • 1+Y=compressedCliffordVertex (heatSectorCoordinates v)+(m:ℂ) • 1
    simp only [v,map_sub,map_add,chord_symbol,map_smul,Y,q,A,smul_smul]
    abel
  have det := congrArg Matrix.det mat
  rw [Matrix.det_mul,freeDiracSymbol_det,freeDiracSymbol_det,heatSectorCoordinates.norm_map] at det
  have hp : 0<m^2+‖p‖^2 := by positivity
  have hv : 0<m^2+‖v‖^2 := by positivity
  change _ = (exp (2*log (m^2+‖v‖^2)-2*log (m^2+‖p‖^2)):ℂ)
  have twice (v : ℝ) (hv : 0<v) : exp (2*log v)=v^2 := by rw [two_mul,exp_add,exp_log hv,sq]
  rw [exp_sub,twice _ hp,twice _ hv,Complex.ofReal_div]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (pow_pos hp 2).ne')).mpr
  simpa only [heatSectorCoordinates.norm_map,add_comm (‖p‖^2),add_comm (‖v‖^2)] using det

/-- The determinant of each physical finite section equals the exponential
of the sum of the manuscript's scalar log densities over its momenta. -/
theorem relative_chord_constant_cell_section {d σ m : ℝ} (hd : 0<d) (hs : 0<σ) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) (S : Finset TorusMode) :
    let a := t • heatSectorCoordinates u.val
    let X := constantCellSpin hd σ e m a
    (1+spinCut X S).det = (exp (∑ k∈S,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t):ℂ) := by
  classical
  intro a X
  let q := boxMomentum d
  let B := fun k : S => (kinetic σ (q k+e • a)-kinetic σ (q k))*freeDiracPropagator m (q k)
  have block : spinCut X S=Matrix.blockDiagonal B := by
    ext ⟨i,l⟩ ⟨j,k⟩
    by_cases eqn : l=k
    · subst k
      simp only [spinCut,X,constantCellSpin,relative_chord_constant_cell_symbol hd hs,if_true,Matrix.blockDiagonal_apply_eq,B,q]
    · have neq : (l:TorusMode)≠k := fun h => eqn (Subtype.ext h)
      simp only [spinCut,X,constantCellSpin,relative_chord_constant_cell_symbol hd hs,if_neg neq,Matrix.zero_mul,Matrix.zero_apply,
        Matrix.blockDiagonal_apply_ne B i j eqn]
  rw [block,←Matrix.blockDiagonal_one,←Matrix.blockDiagonal_add,Matrix.det_blockDiagonal]
  change (∏ k : S,(1+B k).det)=_
  have he (k : S) : (1+B k).det=(exp (constantFieldDensity e m σ (heatSectorCoordinates.symm (q k)) u t):ℂ) := by
    simpa only [B,a,LinearIsometryEquiv.apply_symm_apply] using mode_det hm e σ t (heatSectorCoordinates.symm (q k)) u
  simp_rw [he]
  rw [←Complex.ofReal_prod,←Real.exp_sum,Finset.sum_coe_sort S (fun k => constantFieldDensity e m σ (heatSectorCoordinates.symm (q k)) u t)]

/-- The determinant of each physical finite section equals the exponential
of the sum of the manuscript's scalar log densities over its momenta. -/
theorem relative_chord_constant_section_value {d σ m : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) (S : Finset TorusMode) :
    let a := t • heatSectorCoordinates u.val
    let X := relativeSpinMatrix (cube hd) hs e m (continuous_const (y:=a))
    (1+spinCut X S).det = (exp (∑ k∈S,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t):ℂ) := by
  simpa only [relative_chord_constant_spin_agrees] using
    relative_chord_constant_cell_section hd hs.1 hm e t u S

/-- The literal finite-volume log densities are absolutely summable over the
momentum lattice at fixed positive width for every real constant field. -/
theorem relative_chord_all_widths_log_summable {d σ m : ℝ} (hd : 0<d) (hs : 0<σ) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) :
    Summable (fun k => constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t) := by
  let shift := (e*t) • heatSectorCoordinates u.val
  have h0 := relative_chord_shifted_kinetic_all_widths hd hs 0
  simp only [add_zero] at h0
  apply (((relative_chord_shifted_kinetic_all_widths hd hs shift).add h0).mul_left (2/m)).of_norm_bounded
  intro k
  let p := heatSectorCoordinates.symm (boxMomentum d k)
  let w := p+(e*t) • u.val
  have bound := soft_log_difference hm (p+softChord σ w-softChord σ p) p
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show p+softChord σ w-softChord σ p-p=softChord σ w-softChord σ p by abel]
  have he z : ‖softChord σ z‖=‖kinetic σ (heatSectorCoordinates z)‖ := by
    rw [←chord_symbol,compressed_clifford_norm,heatSectorCoordinates.norm_map]
  simpa only [he,w,p,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply,shift,Pi.add_apply] using norm_sub_le (softChord σ w) (softChord σ p)

/-- The literal finite-volume log densities are absolutely summable over the
momentum lattice at fixed positive width for every real constant field. -/
theorem relative_chord_constant_log_summable {d σ m : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) :
    Summable (fun k => constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t) := by
  exact relative_chord_all_widths_log_summable hd hs.1 hm e t u

/-- The ordinary determinant is strictly positive on every constant-field
ray. Its logarithm is the absolutely convergent sum in the original plane
coordinates, with no small-charge assumption. -/
theorem relative_chord_constant_cell_positive_limit {d σ m : ℝ} (hd : 0<d) (hs : 0<σ) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) :
    let a := t • heatSectorCoordinates u.val
    let X := constantCellSpin hd σ e m a
    let L := ∑' k,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t
    Tendsto (fun S : Finset TorusMode => (1+spinCut X S).det) atTop (𝓝 (exp L:ℂ)) ∧ 0<exp L := by
  intro a X L
  refine ⟨?_,exp_pos _⟩
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (relative_chord_all_widths_log_summable hd hs hm e t u).hasSum
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr
    (fun S => (relative_chord_constant_cell_section hd hs hm e t u S).symm)

/-- The ordinary determinant is strictly positive on every constant-field
ray. Its logarithm is the absolutely convergent sum in the original plane
coordinates, with no small-charge assumption. -/
theorem relative_chord_constant_positive_limit {d σ m : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e t : ℝ) (u : ConeUnitDirection) :
    let a := t • heatSectorCoordinates u.val
    let X := relativeSpinMatrix (cube hd) hs e m (continuous_const (y:=a))
    let L := ∑' k,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t
    Tendsto (fun S : Finset TorusMode => (1+spinCut X S).det) atTop (𝓝 (exp L:ℂ)) ∧ 0<exp L := by
  simpa only [relative_chord_constant_spin_agrees] using
    relative_chord_constant_cell_positive_limit hd hs.1 hm e t u

end UV.RelativeSoft
