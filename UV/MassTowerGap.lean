import UV.ContinueOpeningCoordinatePVM
import UV.ContinuationSectorPlane
import UV.RevisionPairThreshold
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-! Two mass channels at fixed total spatial momentum, and the
infinite-dimensional charged pair block on its multiplication domain. -/

noncomputable section
open Set Real MeasureTheory Filter UV.SectorPlane
open scoped ComplexInnerProductSpace
namespace UV.MassTower

abbrev energy (m : ℝ) (k : Spatial) := UV.RevisionPairThreshold.massiveEnergy m k

private theorem mass_scale {s : ℝ} (hs : 0≤s) (m : ℝ) (P : Spatial) :
    energy (s*m) (s • P) = s*energy m P := by
  unfold energy UV.RevisionPairThreshold.massiveEnergy
  rw [norm_smul,Real.norm_of_nonneg hs,show (s*‖P‖)^2+(s*m)^2 = s^2*(‖P‖^2+m^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq hs]

/-- The continuum threshold is attained at equal velocities, even for
unequal positive masses on the locked three-dimensional spatial plane. -/
theorem pair_threshold (P : Spatial) {m₁ m₂ : ℝ} (h₁ : 0<m₁) (h₂ : 0<m₂) :
    IsLeast (range (fun k : Spatial => energy m₁ k + energy m₂ (P-k))) (energy (m₁+m₂) P) := by
  have hm := add_pos h₁ h₂
  let s := m₁/(m₁+m₂)
  let t := m₂/(m₁+m₂)
  have hs : 0<s := div_pos h₁ hm
  have ht : 0<t := div_pos h₂ hm
  have hst : s+t=1 := by dsimp [s,t]; field_simp
  have he : P-s • P=t • P := by rw [←show 1-s=t by linarith,sub_smul,one_smul]
  constructor
  · refine ⟨s • P,?_⟩
    have hm₁ : s*(m₁+m₂)=m₁ := div_mul_cancel₀ _ hm.ne'
    have hm₂ : t*(m₁+m₂)=m₂ := div_mul_cancel₀ _ hm.ne'
    change energy m₁ (s • P) + energy m₂ (P-s • P) = _
    have hleft := mass_scale hs.le (m₁+m₂) P
    have hright := mass_scale ht.le (m₁+m₂) P
    rw [hm₁] at hleft; rw [hm₂] at hright
    rw [he,hleft,hright,←add_mul,hst,one_mul]
  · rintro _ ⟨k,rfl⟩
    let v := WithLp.toLp 2 (k,m₁)
    let w := WithLp.toLp 2 (P-k,m₂)
    have h := norm_add_le v w
    simpa only [v,w,energy,UV.RevisionPairThreshold.massiveEnergy,WithLp.prod_norm_eq_of_L2,
      WithLp.add_fst,WithLp.add_snd,WithLp.toLp_fst,WithLp.toLp_snd,add_sub_cancel,Real.norm_eq_abs,sq_abs] using h

section Operators
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
abbrev H := Lp ℂ 2 μ

private def rootWeight (c w : ℝ) := (sqrt (max c w))⁻¹
private theorem weight_borel {c : ℝ} (hc : 0<c) : UV.sourceBoundedBorel (rootWeight c) := by
  refine ⟨by unfold rootWeight; fun_prop, (sqrt c)⁻¹,by positivity,fun s => ?_⟩
  change |(sqrt (max c s))⁻¹|≤_
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (sqrt_pos.mpr hc) (sqrt_le_sqrt (le_max_left ..))

private def half (c : ℝ) (w : X → ℝ) (hw : Measurable w) : H μ →L[ℂ] H μ :=
  UV.openingCoordinateAction μ w hw (rootWeight c)

private theorem half_adj {c : ℝ} (hc : 0<c) (w : X → ℝ) (hw : Measurable w) :
    (half μ c w hw).adjoint=half μ c w hw :=
  (UV.openingCoordinateBorel μ w hw).selfAdjoint _ (weight_borel hc)

private theorem half_eq {c : ℝ} (hc : 0<c) (w : X → ℝ) (hw : Measurable w) (hb : ∀ i, c≤w i)
    (u y : H μ) : u = half μ c w hw (half μ c w hw y) ↔ ∀ᵐ i ∂μ, (w i:ℂ)*u i=y i := by
  let S := half μ c w hw
  have coeff (i : X) : (w i:ℂ)*(rootWeight c (w i):ℂ)*(rootWeight c (w i):ℂ)=1 := by
    have h := sqrt_pos.mpr (hc.trans_le (hb i))
    unfold rootWeight
    rw [max_eq_right (hb i)]
    norm_cast
    field_simp
    nlinarith [sq_sqrt (hc.trans_le (hb i)).le]
  have row (v : H μ) := UV.opening_coordinate_action_ae μ w hw (weight_borel hc) v
  constructor
  · rintro rfl
    filter_upwards [row (S y),row y] with i h₁ h₂
    change (S (S y)) i = _ at h₁
    change (S y) i = _ at h₂
    change _ * (S (S y)) i=_
    rw [h₁,h₂,←mul_assoc,←mul_assoc,coeff,one_mul]
  · intro h
    apply Lp.ext
    filter_upwards [h,row (S y),row y] with i e h₁ h₂
    change (S (S y)) i = _ at h₁
    change (S y) i = _ at h₂
    change _=(S (S y)) i
    rw [h₁,h₂,←e]
    linear_combination -(u i)*(coeff i)

/-- Solving the unbounded two-band equation uses the bounded Schur
operator I+AA*, so an arbitrary bounded off-diagonal hopping is allowed. -/
theorem diagonal_gap (w : X → ℝ) (hw : Measurable w) {E ζ : ℝ} (hz : |ζ|<E)
    (hgap : ∀ i, E≤w i) (K : H μ →L[ℂ] H μ) (f g : H μ) :
    ∃! v : H μ × H μ, (∀ᵐ i ∂μ, ((w i-ζ:ℝ):ℂ)*v.1 i+(K v.2) i=f i) ∧
      (∀ᵐ i ∂μ, (K.adjoint v.1) i-((w i+ζ:ℝ):ℂ)*v.2 i=g i) := by
  let c := E-|ζ|
  have hc : 0<c := sub_pos.mpr hz
  let S := half μ c (fun i => w i-ζ) (hw.sub_const _)
  let T := half μ c (fun i => w i+ζ) (hw.add_const _)
  let A := S*(K*T)
  let D := (1:H μ →L[ℂ] H μ)+A*star A
  have hD : IsUnit D := CStarAlgebra.isUnit_of_le isUnit_one zero_le_one (le_add_of_nonneg_right (mul_star_self_nonneg A))
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hD
  have hstar : star A = T*(K.adjoint*S) := by
    change star (S*(K*T))=_
    simp only [star_mul]
    change (T.adjoint*K.adjoint)*S.adjoint=_
    rw [half_adj μ hc,half_adj μ hc,mul_assoc]
  have one (u v : H μ) : (∀ᵐ i ∂μ, ((w i-ζ:ℝ):ℂ)*u i+(K v) i=f i) ↔ u=S (S (f-K v)) := by
    rw [half_eq μ hc _ _ (fun i => by dsimp [c]; linarith [hgap i,le_abs_self ζ])]; apply eventually_congr
    filter_upwards [Lp.coeFn_sub f (K v)] with i hi; rw [hi]; exact eq_sub_iff_add_eq.symm
  have two (u v : H μ) : (∀ᵐ i ∂μ, (K.adjoint u) i-((w i+ζ:ℝ):ℂ)*v i=g i) ↔ v=T (T (K.adjoint u-g)) := by
    rw [half_eq μ hc _ _ (fun i => by dsimp [c]; linarith [hgap i,neg_le_abs ζ])]; apply eventually_congr
    filter_upwards [Lp.coeFn_sub (K.adjoint u) g] with i hi; rw [hi]; simp only [Pi.sub_apply]; constructor <;> intro h <;> linear_combination -h
  obtain ⟨x,hx⟩ := hbij.2 (S f+A (T g))
  let y := (star A) x-T g
  have hx' : x=S (f-K (T y)) := by
    change x+A ((star A) x)=S f+A (T g) at hx
    simp only [y,map_sub]
    change x=S f-(A ((star A) x)-A (T g))
    abel_nf at hx ⊢
    linear_combination (norm := abel) hx
  have hy : y=T (K.adjoint (S x)-g) := by simp [y,hstar,ContinuousLinearMap.mul_apply]
  refine ⟨(S x,T y),⟨(one _ _).mpr (congrArg S hx'),(two _ _).mpr (congrArg T hy)⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  let x' := S (f-K v)
  let y' := T (K.adjoint u-g)
  have eu : u=S x' := (one u v).mp hu
  have ev : v=T y' := (two u v).mp hv
  have e₁ : x'=S f-A y' := by change S (f-K v)=_; rw [map_sub,ev]; rfl
  have e₂ : y'=(star A) x'-T g := by change T (K.adjoint u-g)=_; rw [map_sub,eu,hstar]; rfl
  have ex : x'=x := by
    apply hbij.1; rw [hx]
    change x'+A ((star A) x')=_
    rw [e₂,map_sub] at e₁
    linear_combination (norm := abel) e₁
  exact Prod.ext (eu.trans (congrArg S ex)) (ev.trans (congrArg T (by rw [e₂,ex])))

private theorem multiplier_form_lower {c : ℝ} (w : X → ℝ) (hb : ∀ i, c≤w i) (u y : H μ)
    (h : ∀ᵐ i ∂μ, (w i:ℂ)*u i=y i) : c*‖u‖^2 ≤ (inner ℂ u y).re := by
  rw [UV.opening_l2_norm_square μ u,←integral_const_mul,L2.inner_def]
  change _ ≤ RCLike.re (∫ i, inner ℂ (u i) (y i) ∂μ)
  rw [←integral_re (L2.integrable_inner (𝕜 := ℂ) u y)]
  apply integral_mono_ae (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul _)
    (L2.integrable_inner (𝕜 := ℂ) u y).re
  filter_upwards [h] with i hi
  rw [←hi,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul]
  change c*‖u i‖^2≤w i*‖u i‖^2
  exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

/-- The squared inverse norm bound on the full two-slot L² sum. -/
theorem inverse_gap_bound (w : X → ℝ) {E ζ : ℝ} (hz : |ζ|<E) (hgap : ∀ i, E≤w i)
    (K : H μ →L[ℂ] H μ) (u v f g : H μ)
    (hu : ∀ᵐ i ∂μ, ((w i-ζ:ℝ):ℂ)*u i+(K v) i=f i)
    (hv : ∀ᵐ i ∂μ, (K.adjoint u) i-((w i+ζ:ℝ):ℂ)*v i=g i) :
    (E-|ζ|)^2*(‖u‖^2+‖v‖^2) ≤ ‖f‖^2+‖g‖^2 := by
  let c := E-|ζ|
  have hc : 0<c := sub_pos.mpr hz
  have h1 := multiplier_form_lower μ (c := c) (fun i => w i-ζ)
    (fun i => by dsimp [c]; linarith [hgap i,le_abs_self ζ]) u (f-K v) (by
    filter_upwards [hu,Lp.coeFn_sub f (K v)] with i h e; rw [e]; exact eq_sub_of_add_eq h)
  have h2 := multiplier_form_lower μ (c := c) (fun i => w i+ζ)
    (fun i => by dsimp [c]; linarith [hgap i,neg_le_abs ζ]) v (K.adjoint u-g) (by
    filter_upwards [hv,Lp.coeFn_sub (K.adjoint u) g] with i h e; rw [e]; simp only [Pi.sub_apply]; linear_combination -h)
  rw [inner_sub_right,Complex.sub_re] at h1 h2
  have he : (inner ℂ v (K.adjoint u)).re=(inner ℂ u (K v)).re := by
    exact (inner_re_symm (𝕜 := ℂ) v (K.adjoint u)).trans (congrArg Complex.re (K.adjoint_inner_left v u))
  have hh : c*(‖u‖^2+‖v‖^2) ≤ ‖u‖*‖f‖+‖v‖*‖g‖ := by
    have hn := (Complex.abs_re_le_norm (inner ℂ v g)).trans (norm_inner_le_norm v g)
    have hm := re_inner_le_norm (𝕜 := ℂ) u f
    change (inner ℂ u f).re ≤ ‖u‖*‖f‖ at hm
    rw [mul_add]; linarith only [h1,h2,he,hm,neg_le_of_abs_le hn]
  change c^2*(‖u‖^2+‖v‖^2)≤_
  nlinarith only [mul_le_mul_of_nonneg_left hh hc.le,sq_nonneg (c*‖u‖-‖f‖),sq_nonneg (c*‖v‖-‖g‖)]

end Operators

/-- No upper mass cutoff is imposed. The input and solution live on all
countably many internal levels, at fixed intrinsic spatial momentum. -/
theorem tower_gap {m ζ : ℝ} (hm : 0<m) (k : Spatial) (levels : ℕ → ℝ) (hn : ∀ j, 0≤levels j)
    (hz : |ζ|<energy m k) (K : H (Measure.count : Measure ℕ) →L[ℂ] H Measure.count)
    (f g : H (Measure.count : Measure ℕ)) :
    let w := fun j => energy (m+levels j) k
    ∃! v : H (Measure.count : Measure ℕ) × H (Measure.count : Measure ℕ),
      ((∀ j, ((w j-ζ:ℝ):ℂ)*v.1 j+(K v.2) j=f j) ∧
      (∀ j, (K.adjoint v.1) j-((w j+ζ:ℝ):ℂ)*v.2 j=g j)) ∧
      (energy m k-|ζ|)^2*(‖v.1‖^2+‖v.2‖^2)≤‖f‖^2+‖g‖^2 := by
  intro w
  have hlo (i) : energy m k≤w i := by
    apply sqrt_le_sqrt; apply add_le_add_left
    exact pow_le_pow_left₀ hm.le (le_add_of_nonneg_right (hn i)) _
  obtain ⟨v,⟨hu,hv⟩,unique⟩ := diagonal_gap Measure.count w (measurable_of_countable _) hz hlo K f g
  refine ⟨v,⟨⟨Measure.ae_count_iff.mp hu,Measure.ae_count_iff.mp hv⟩,inverse_gap_bound _ w hz hlo K _ _ _ _ hu hv⟩,?_⟩
  exact fun y H => unique _ ⟨ae_of_all _ H.1.1,ae_of_all _ H.1.2⟩

end UV.MassTower
