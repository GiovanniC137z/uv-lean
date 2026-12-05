import UV.PhotonJacobiBond
import UV.PhotonPositiveBand

/-! The hard cost of the resolved bond. Its coefficient comes from the
large-X limit of the actual tail resolvent on the normalized Jacobi vector. -/
noncomputable section
open MeasureTheory Filter Set Real UV.SectorPlane
open scoped InnerProductSpace Topology
namespace UV.PhotonJacobi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T : H →ₗ.[ℂ] H}

private theorem resolvent_bound (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    {X : ℝ} (r : ClosingUnboundedResolvent T (X:ℂ)) (v : H) :
    X*‖r.map v‖≤‖v‖ := by
  let y : T.domain := ⟨r.map v,r.inDomain v⟩
  have eq := congrArg (fun v => (inner ℂ (y:H) v).re) (r.rightInverse v)
  change (inner ℂ (y:H) ((X:ℂ) • (y:H)+T y)).re=(inner ℂ (y:H) v).re at eq
  rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at eq
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at eq
  have re : ((‖(y:H)‖ : ℂ)^2).re=‖(y:H)‖^2 := by norm_cast
  rw [show ((RCLike.ofReal ‖(y:H)‖ : ℂ)^2).re=‖(y:H)‖^2 from re] at eq
  change X*‖(y:H)‖^2+(inner ℂ (y:H) (T y)).re=_ at eq
  change X*‖(y:H)‖≤‖v‖
  by_cases hy : (y:H)=0
  · simp [hy]
  · have le := re_inner_le_norm (𝕜:=ℂ) (y:H) v
    change (inner ℂ (y:H) v).re≤‖(y:H)‖*‖v‖ at le
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
    nlinarith only [eq,le,positive y]

variable (R : ∀ (X : ℝ), 0<X → ClosingUnboundedResolvent T (X:ℂ))

def tailEntry (w : H) (X : ℝ) : ℂ :=
  if hx : 0<X then inner ℂ w ((R X hx).map w) else 0

private def scaledTail (X : ℝ) (w : H) : H :=
  if hx : 0<X then (X:ℂ) • (R X hx).map w else 0

private theorem domain_limit (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : T.domain) : Tendsto (fun X => scaledTail R X w) atTop (𝓝 (w:H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun X : ℝ => ‖T w‖*X⁻¹)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    let r := R X hx
    have left := r.leftInverse w
    rw [map_add,map_smul] at left
    have term : scaledTail R X w-(w:H)= -r.map (T w) := by
      rw [scaledTail,dif_pos hx]
      calc _ = (X:ℂ) • r.map (w:H)-((X:ℂ) • r.map (w:H)+r.map (T w)) := congrArg (_ - ·) left.symm
           _ = _ := by abel
    rw [term,norm_neg,←div_eq_mul_inv,le_div_iff₀ hx]
    simpa only [mul_comm] using resolvent_bound positive r (T w)
  · simpa using ((tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0)).const_mul ‖T w‖)

/-- Strong convergence of X(X+T)⁻¹ for every tail vector. Positivity gives a
uniform contraction and self-adjointness supplies the dense operator domain. -/
theorem tail_entry_limit [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re) (w : H) (unit : ‖w‖=1) :
    Tendsto (fun X : ℝ => (X:ℂ)*tailEntry R w X) atTop (𝓝 1) := by
  have strong : Tendsto (fun X => scaledTail R X w) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    obtain ⟨y,hy,distY⟩ := Metric.mem_closure_iff.mp (self.dense_domain w) (ε/4) (by positivity)
    have atY := Metric.tendsto_nhds.mp (domain_limit R positive ⟨y,hy⟩) (ε/2) (by positivity)
    filter_upwards [atY,eventually_gt_atTop (0:ℝ)] with X near hx
    have contract : dist (scaledTail R X w) (scaledTail R X y)≤dist w y := by
      simp only [scaledTail,dif_pos hx,dist_eq_norm,←smul_sub,←map_sub,norm_smul,
        Complex.norm_real,Real.norm_of_nonneg hx.le]
      exact resolvent_bound positive (R X hx) (w-y)
    have triangle := dist_triangle (scaledTail R X w) (scaledTail R X y) w
    have triangle' := dist_triangle (scaledTail R X y) y w
    rw [dist_comm y w] at triangle'
    change dist (scaledTail R X y) y<ε/2 at near
    linarith only [contract,near,distY,triangle,triangle']
  have lim := ((innerSL ℂ w).continuous.tendsto w).comp strong
  apply (show Tendsto (fun X => inner ℂ w (scaledTail R X w)) atTop (𝓝 1) from by
    simpa only [Function.comp_def,innerSL_apply,inner_self_eq_norm_sq_to_K,unit,
      RCLike.ofReal_one,one_pow] using lim).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp only [scaledTail,tailEntry,dif_pos hx,inner_smul_right]

def freeDiag (a₀ a₁ b₀ X : ℝ) := (X+a₀)/((X+a₀)*(X+a₁)-b₀^2)

theorem free_diag_limit (a₀ a₁ b₀ : ℝ) :
    Tendsto (fun X => X*freeDiag a₀ a₁ b₀ X) atTop (𝓝 1) := by
  have inv := (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0))
  have num := tendsto_const_nhds (x:=(1:ℝ)) |>.add (inv.const_mul a₀)
  have den := (num.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add (inv.const_mul a₁))).sub
    ((inv.const_mul b₀).pow 2)
  have limit := num.div den (by norm_num)
  apply (show Tendsto (fun X : ℝ => (1+a₀*X⁻¹)/((1+a₀*X⁻¹)*(1+a₁*X⁻¹)-(b₀*X⁻¹)^2)) atTop (𝓝 1)
    from by simpa using limit).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  dsimp [freeDiag]
  have h : ((1+a₀*X⁻¹)*(1+a₁*X⁻¹)-(b₀*X⁻¹)^2) =
      ((X+a₀)*(X+a₁)-b₀^2)/X^2 := by field_simp
  rw [h,show 1+a₀*X⁻¹=(X+a₀)/X by field_simp]
  generalize (X+a₀)*(X+a₁)-b₀^2 = p
  by_cases hp : p=0
  · simp [hp]
  · field_simp

def bondCoefficient (a₀ a₁ b₀ : ℝ) (w : H) (X : ℝ) :=
  freeDiag a₀ a₁ b₀ X * (tailEntry R w X).re

theorem hard_coefficient [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : H) (unit : ‖w‖=1) (a₀ a₁ b₀ : ℝ) :
    Tendsto (fun X => X^2*bondCoefficient R a₀ a₁ b₀ w X) atTop (𝓝 1) := by
  have tail := (Complex.continuous_re.tendsto _).comp (tail_entry_limit R self positive w unit)
  have re : Tendsto (fun X : ℝ => X*(tailEntry R w X).re) atTop (𝓝 1) := by
    simpa [Function.comp_def,Complex.mul_re] using tail
  convert (free_diag_limit a₀ a₁ b₀).mul re using 1
  · funext X; dsimp [bondCoefficient]; ring
  · norm_num

theorem bond_coefficient_vanishes [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : H) (unit : ‖w‖=1) (a₀ a₁ b₀ : ℝ) :
    Tendsto (bondCoefficient R a₀ a₁ b₀ w) atTop (𝓝 0) := by
  have inv := (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0))
  have h := (hard_coefficient R self positive w unit a₀ a₁ b₀).mul (inv.pow 2)
  rw [zero_pow (by norm_num : 2≠0),one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  field_simp

/-- First coefficient of the full logarithm in the squared bond strength. -/
theorem logarithm_slope (c : ℝ) : HasDerivAt (fun h : ℝ => log (1-h*c)) (-c) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).mul_const c)
  simpa using h.log (by simp : (1:ℝ)-id 0*c≠0)

/-- With the four-dimensional radial measure and the real Gaussian factor
one half, the coefficient per transverse component is −λ²/(32π² X) to
leading order. The logarithm is differentiated at the free operator. -/
theorem gaussian_radial_leading [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : H) (unit : ‖w‖=1) (a₀ a₁ b₀ lam : ℝ) :
    Tendsto (fun X : ℝ => X*((X/(32*π^2))*(lam^2*
      deriv (fun h : ℝ => log (1-h*bondCoefficient R a₀ a₁ b₀ w X)) 0)))
      atTop (𝓝 (-lam^2/(32*π^2))) := by
  simp_rw [(logarithm_slope _).deriv]
  convert (hard_coefficient R self positive w unit a₀ a₁ b₀).mul_const (-lam^2/(32*π^2)) using 1
  · funext X; ring
  · simp

/-- If the bond is unattenuated the individual quadratic log-determinant
coefficient has at least logarithmic absolute radial cost. -/
theorem bare_logarithm [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : H) (unit : ‖w‖=1) (a₀ a₁ b₀ : ℝ) {lam : ℝ} (hl : lam≠0) (start : ℝ) :
    ¬IntegrableOn (fun X => X*|lam^2*bondCoefficient R a₀ a₁ b₀ w X|) (Ioi start) := by
  let c := bondCoefficient R a₀ a₁ b₀ w
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((hard_coefficient R self positive w unit a₀ a₁ b₀).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)))
  intro hi
  apply UV.PhotonSewing.not_integrable_of_inverse_tail (F:=fun X => X*|lam^2*c X|)
    (c:=lam^2/2) (R:=max (max 1 r) start) (by positivity)
    (zero_lt_one.trans_le ((le_max_left 1 r).trans (le_max_left ..))) _ <|
    hi.mono_set (Ioi_subset_Ioi (le_max_right ..))
  intro X hx
  have hx := (le_max_left (max 1 r) start).trans_lt hx
  have xp := zero_lt_one.trans_le ((le_max_left 1 r).trans hx.le)
  have half : 1/2<X^2*c X := hr X ((le_max_right 1 r).trans hx.le)
  rw [div_le_iff₀ xp]
  have bound := mul_le_mul_of_nonneg_left half.le (sq_nonneg lam)
  calc lam^2/2 ≤ X*(lam^2*c X)*X := by linarith only [bound]
       _ ≤ X*|lam^2*c X| * X := by gcongr; exact le_abs_self _

/-- A momentum-dependent bond with an integrable full logarithm must have
finite squared amplitude against dX/X in the UV. -/
theorem attenuation_necessary [CompleteSpace H] (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re)
    (w : H) (unit : ‖w‖=1) (a₀ a₁ b₀ : ℝ) {lam : ℝ} (hl : lam≠0)
    (f : ℝ→ℝ) (hm : Measurable f)
    (pos : ∀ᶠ X in atTop,0<1-lam^2*(f X)^2*bondCoefficient R a₀ a₁ b₀ w X)
    (start : ℝ)
    (finite : IntegrableOn (fun X => X*|log (1-lam^2*(f X)^2*bondCoefficient R a₀ a₁ b₀ w X)|)
      (Ioi start)) : ∃ r≥1,IntegrableOn (fun X => (f X)^2/X) (Ioi r) := by
  let c := bondCoefficient R a₀ a₁ b₀ w
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((hard_coefficient R self positive w unit a₀ a₁ b₀).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)))
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp pos
  let cutoff := max (max 1 r) (max r₀ start)
  have hard : max 1 r≤cutoff := le_max_left ..
  have keep : max r₀ start≤cutoff := le_max_right ..
  refine ⟨cutoff,(le_max_left 1 r).trans hard,?_⟩
  apply ((finite.mono_set (Ioi_subset_Ioi ((le_max_right r₀ start).trans keep))).const_mul (2/lam^2)).mono' ((hm.pow_const 2).div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hx
  have above := (le_max_left r₀ start).trans (keep.trans hx.le)
  have hx := hard.trans_lt hx
  have xp := zero_lt_one.trans_le ((le_max_left 1 r).trans hx.le)
  have half : 1/2<X^2*c X := hr X ((le_max_right 1 r).trans hx.le)
  let y := lam^2*(f X)^2*c X
  have bound : y ≤ |log (1-y)| := by
    have le := log_le_sub_one_of_pos (hr₀ X above)
    change log (1-y)≤1-y-1 at le
    linarith only [le,neg_le_abs (log (1-y))]
  change ‖(f X)^2/X‖≤(2/lam^2)*(X*|log (1-y)|)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) xp.le),div_le_iff₀ xp]
  have H := mul_le_mul_of_nonneg_left half.le (sq_nonneg (f X))
  calc (f X)^2 ≤ 2*X^2*(f X)^2*c X := by linarith only [H]
       _ = (2/lam^2)*(X*y)*X := by dsimp [y]; field_simp
       _ ≤ _ := by gcongr

end UV.PhotonJacobi
