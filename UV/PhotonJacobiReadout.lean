import UV.PhotonJacobiUltraviolet
import UV.PhotonJacobiMomentRigidity
import UV.ContinueRealPoleChart

/-! The same single bond is tested at the physical photon port and in the
resolved vacuum. A finite absolute hard logarithm excludes a new positive
continuum in this comparison, with both free Jacobi nodes kept explicitly. -/
noncomputable section
open UV.SectorPlane Filter MeasureTheory Set Real
open scoped InnerProductSpace Topology ComplexConjugate
namespace UV.PhotonJacobi

def minor (a₀ a₁ b₀ X : ℝ) := (X+a₀)*(X+a₁)-b₀^2
def freePhoton (a₀ a₁ b₀ X : ℝ) := (X+a₁)/minor a₀ a₁ b₀ X

/-- Both poles and their positive weights follow from the positive Jacobi
compression. The reference diagonal is for the photon vector u₀. -/
theorem free_nodes {a₀ a₁ b₀ : ℝ} (ha : 0≤a₀) (hb : 0≤a₁) (hn : b₀≠0)
    (hJ : b₀^2≤a₀*a₁) :
    ∃ l r u v : ℝ, 0≤l ∧ l<r ∧ 0<u ∧ 0<v ∧ u+v=1 ∧
      (∀ X, minor a₀ a₁ b₀ X=(X+l)*(X+r)) ∧
      ∀ X>0,freePhoton a₀ a₁ b₀ X=nodeTransform l r u v X := by
  let d := sqrt ((a₀-a₁)^2+4*b₀^2)
  have sq : d^2=(a₀-a₁)^2+4*b₀^2 := sq_sqrt (by positivity)
  have dp : 0<d := sqrt_pos.mpr (by positivity)
  let l := (a₀+a₁-d)/2
  let r := (a₀+a₁+d)/2
  have sum : l+r=a₀+a₁ := by dsimp [l,r]; ring
  have prod : l*r=a₀*a₁-b₀^2 := by dsimp [l,r]; nlinarith only [sq]
  have rp : 0<r := by dsimp [r]; linarith
  have lp := nonneg_of_mul_nonneg_left (show 0≤l*r from prod ▸ sub_nonneg.mpr hJ) rp
  have between : (a₁-l)*(r-a₁)=b₀^2 := by nlinarith only [prod,congrArg (a₁*·) sum]
  have lr : l<r := by dsimp [l,r]; linarith
  have left : 0<a₁-l := by
    by_contra! h; have rt : 0≤r-a₁ := by linarith
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h rt,between,sq_pos_of_ne_zero hn]
  have right : 0<r-a₁ := by
    exact pos_of_mul_pos_right (between.symm ▸ sq_pos_of_ne_zero hn) left.le
  have den := sub_pos.mpr lr
  let u := (a₁-l)/(r-l)
  let v := (r-a₁)/(r-l)
  have total : u+v=1 := by dsimp [u,v]; field_simp; ring
  have mix : u*r+v*l=a₁ := by dsimp [u,v]; field_simp; ring
  have factor (X : ℝ) : minor a₀ a₁ b₀ X=(X+l)*(X+r) := by
    dsimp [minor]; nlinarith only [prod,congrArg (X*·) sum]
  refine ⟨l,r,u,v,lp,lr,div_pos left den,div_pos right den,total,factor,?_⟩
  intro X hx
  have x₁ := add_pos_of_pos_of_nonneg hx lp
  have x₂ := add_pos hx rp
  rw [freePhoton,factor,nodeTransform]
  field_simp
  nlinarith only [mix,congrArg (X*·) total]

private theorem vanishing_sequence (f : ℝ→ℝ) {r : ℝ} (hr : 1≤r)
    (hf : IntegrableOn (fun X => (f X)^2/X) (Ioi r)) :
    ∃ x : ℕ→ℝ,(∀ n,0<x n) ∧ Monotone x ∧ Tendsto x atTop atTop ∧ Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  have pick (n : ℕ) : ∃ X>max r (n:ℝ), |f X|<1/((n:ℝ)+1) := by
    by_contra! h
    apply UV.PhotonSewing.not_integrable_of_inverse_tail (F:=fun X => (f X)^2/X)
      (c:=(1/((n:ℝ)+1))^2) (R:=max r (n:ℝ)) (by positivity)
      (zero_lt_one.trans_le (hr.trans (le_max_left ..))) _ (hf.mono_set (Ioi_subset_Ioi (le_max_left ..)))
    intro X hx
    have xp := zero_lt_one.trans_le (hr.trans ((le_max_left r _).trans hx.le))
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (by positivity) (h X hx) 2) xp.le
  choose y hy small using pick
  have top := tendsto_atTop_mono (fun n : ℕ => (le_max_right r (n:ℝ)).trans (hy n).le) tendsto_natCast_atTop_atTop
  have decay := squeeze_zero_norm (f:=fun n => f (y n)) (fun n => (small n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,hφ,strict⟩ := strictMono_subseq_of_tendsto_atTop top
  exact ⟨y ∘ φ,fun n => zero_lt_one.trans_le (hr.trans ((le_max_left r _).trans (hy (φ n)).le)),
    strict.monotone,top.comp hφ.tendsto_atTop,decay.comp hφ.tendsto_atTop⟩

private theorem scaled_minor_limit (a₀ a₁ b₀ : ℝ) :
    Tendsto (fun X => minor a₀ a₁ b₀ X/X^2) atTop (𝓝 1) := by
  have inv := (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0))
  have h := ((tendsto_const_nhds (x:=(1:ℝ)) |>.add (inv.const_mul a₀)).mul
    (tendsto_const_nhds (x:=(1:ℝ)) |>.add (inv.const_mul a₁))).sub ((inv.const_mul b₀).pow 2)
  apply (show Tendsto (fun X : ℝ => (1+a₀*X⁻¹)*(1+a₁*X⁻¹)-(b₀*X⁻¹)^2) atTop (𝓝 1)
    from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  unfold minor; field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (R : ∀ (X : ℝ),0<X → ClosingUnboundedResolvent T (X:ℂ))

private theorem tail_real (self : IsSelfAdjoint T) (w : H) {X : ℝ} (hx : 0<X) :
    ((tailEntry R w X).re : ℂ)=tailEntry R w X := by
  let r := R X hx
  have symm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (closing_real_pole_map_selfAdjoint self r)
  have eq := (inner_conj_symm (𝕜:=ℂ) (r.map w) w).trans (symm w w)
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im,tailEntry,dif_pos hx]
    change 0=(inner ℂ w (r.map w)).im
    have im := congrArg Complex.im eq
    change -(inner ℂ w (r.map w)).im=(inner ℂ w (r.map w)).im at im
    linarith only [im]

/-- The logarithm in the vacuum criterion uses the determinant of the very
same relative operator as the photon equation. -/
theorem real_determinant (self : IsSelfAdjoint T) (w : H) (unit : ‖w‖=1)
    {a₀ a₁ b₀ X : ℝ} (hx : 0<X) (hp : minor a₀ a₁ b₀ X≠0) (lam : ℝ) :
    (bondMatrix (R X hx) (X+a₀:ℝ) (X+a₁:ℝ) b₀ lam w).det =
      ((1-lam^2*bondCoefficient R a₀ a₁ b₀ w X : ℝ):ℂ) := by
  have hp' : ((X+a₀:ℝ):ℂ)*(X+a₁:ℝ)-(b₀:ℂ)^2≠0 := by exact_mod_cast hp
  rw [resolved_det _ hp' _ _ unit,bondCoefficient,freeDiag]
  push_cast
  rw [tail_real R self w hx,tailEntry,dif_pos hx]
  ring

/-- A massive Stieltjes law seen at the u₀ port of an attenuated Jacobi
bond cannot acquire a new band if the resolved hard logarithm is finite.
The only input on the unknown law is positivity, nonnegative support, and
existence of its Euclidean integrals. -/
theorem no_new_band (self : IsSelfAdjoint T)
    (positive : ∀ y : T.domain,0≤(inner ℂ (y:H) (T y)).re) (w : H) (unit : ‖w‖=1)
    {a₀ a₁ b₀ lam : ℝ} (ha : 0≤a₀) (hb : 0≤a₁) (hb₀ : b₀≠0) (hJ : b₀^2≤a₀*a₁) (hlam : lam≠0)
    (f : ℝ→ℝ) (meas : Measurable f)
    (bounded : ∃ B : ℝ,∀ X>0,|f X|≤B) (start : ℝ)
    (finite : IntegrableOn (fun X => X*|log (1-lam^2*(f X)^2*bondCoefficient R a₀ a₁ b₀ w X)|) (Ioi start))
    (ν : Measure ℝ) (hs : ∀ᵐ s ∂ν,0≤s) (hi : ∀ X>0,Integrable (fun s => (X+s)⁻¹) ν)
    (observed : ∀ (X : ℝ),0<X →∃ y : ℂ, ∃ z : T.domain,
      shift T X (X+a₀:ℝ) (X+a₁:ℝ) b₀ (lam*f X:ℝ) w ((transform ν X:ℂ),y,z)=(1,0,0)) :
    ∃ l r u v : ℝ, 0≤l ∧ l<r ∧ 0<u ∧ 0<v ∧ u+v=1 ∧
      (∀ X, minor a₀ a₁ b₀ X=(X+l)*(X+r)) ∧
      (∀ X>0, freePhoton a₀ a₁ b₀ X=nodeTransform l r u v X) ∧
      (∀ᵐ s ∂ν, s=l ∨ s=r) ∧ ν.real {l}=u ∧ ν.real {r}=v := by
  obtain ⟨l,r,u,v,lp,lr,up,vp,total,factor,free⟩ := free_nodes ha hb hb₀ hJ
  let p := minor a₀ a₁ b₀
  have factor' (X : ℝ) : p X=(X+l)*(X+r) := factor X
  let C := bondCoefficient R a₀ a₁ b₀ w
  have zeroC := bond_coefficient_vanishes R self positive w unit a₀ a₁ b₀
  obtain ⟨B,hB⟩ := bounded
  have limC : Tendsto (fun X => (lam^2*B^2)*|C X|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using zeroC.abs.const_mul (lam^2*B^2)
  have pos : ∀ᶠ X in atTop,0<1-lam^2*(f X)^2*C X := by
    filter_upwards [limC.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with X h hx
    have le : (f X)^2≤B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hB X hx) 2
    apply sub_pos.mpr
    calc lam^2*(f X)^2*C X ≤ lam^2*(f X)^2*|C X| := by gcongr; exact le_abs_self _
         _ ≤ (lam^2*B^2)*|C X| := by gcongr
         _ < _ := h
  obtain ⟨R₁,h₁,hf⟩ := attenuation_necessary R self positive w unit a₀ a₁ b₀ hlam f meas pos start finite
  obtain ⟨x,hx,mono,top,decay⟩ := vanishing_sequence f h₁ hf
  let t := fun X => (tailEntry R w X).re
  have id (X : ℝ) (hX : 0<X) :
      p X^2*(transform ν X-freePhoton a₀ a₁ b₀ X)=
        (lam*f X)^2*b₀^2*t X/(1-(lam*f X)^2*C X) := by
    obtain ⟨y,z,sol⟩ := observed X hX
    have hp : 0<p X := by
      rw [factor']; exact mul_pos (add_pos_of_pos_of_nonneg hX lp) (add_pos_of_pos_of_nonneg hX (lp.trans lr.le))
    have cp : ((X+a₀:ℝ):ℂ)*(X+a₁:ℝ)-(b₀:ℂ)^2≠0 := by exact_mod_cast hp.ne'
    have h := (photon_identity (R X hX) cp (by exact_mod_cast hb₀) w (_,y,z) sol).2
    change _^2*((transform ν X:ℂ)-(((X+a₁:ℝ):ℂ)*1-(b₀:ℂ)*0)/_)=_ at h
    simp only [mul_one,mul_zero,sub_zero] at h
    have tr : (t X:ℂ)=inner ℂ w ((R X hX).map w) := by
      simpa only [t,tailEntry,dif_pos hX] using tail_real R self w hX
    rw [←tr] at h
    dsimp only [p,minor,freePhoton,C,bondCoefficient,freeDiag,t]
    apply Complex.ofReal_injective
    push_cast at h ⊢
    simpa only [mul_assoc,t] using h
  have tail := (Complex.continuous_re.tendsto _).comp ((tail_entry_limit R self positive w unit).comp top)
  have tail' : Tendsto (fun n => x n*t (x n)) atTop (𝓝 1) := by
    simpa [Function.comp_def,t,Complex.mul_re] using tail
  have zero : Tendsto (fun n => C (x n)) atTop (𝓝 0) := zeroC.comp top
  have den := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (((decay.const_mul lam).pow 2).mul zero)
  have lim := ((((decay.const_mul lam).pow 2).mul_const (b₀^2)).mul tail') |>.div den (by norm_num)
  have big := lim.div (((scaled_minor_limit a₀ a₁ b₀).comp top).pow 2) (by norm_num)
  have error : Tendsto (fun n => (x n)^5*(transform ν (x n)-nodeTransform l r u v (x n))) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => (lam*f (x n))^2*b₀^2*(x n*t (x n))/(1-(lam*f (x n))^2*C (x n))/
      (p (x n)/(x n)^2)^2) atTop (𝓝 0) from by simpa using big).congr
    intro n
    let X := x n
    have hX := hx n
    have hp : p X≠0 := by
      rw [factor']; exact (mul_pos (add_pos_of_pos_of_nonneg hX lp) (add_pos_of_pos_of_nonneg hX (lp.trans lr.le))).ne'
    rw [←free X hX]
    let delta := transform ν X-freePhoton a₀ a₁ b₀ X
    let den := 1-(lam*f X)^2*C X
    let num := (lam*f X)^2*b₀^2
    change num*(X*t X)/den/(p X/X^2)^2=X^5*delta
    have eq : p X^2*delta=num*t X/den := id X hX
    calc num*(X*t X)/den/(p X/X^2)^2 = (num*t X/den)*X/(p X/X^2)^2 := by ring
         _ = _ := by rw [←eq]; generalize p X=q at hp ⊢; field_simp

  have mom := two_node_moments hs lp (lp.trans lr.le) up.le vp.le hx mono top (fun n => hi _ (hx n)) error
  have support := only_two_nodes hs lp (lp.trans lr.le) up.le vp.le hx mono top (fun n => hi _ (hx n)) error
  have zero := mom 0 (by decide)
  have first := mom 1 (by decide)
  simp only [pow_zero,mul_one,pow_one] at zero first
  have left := node_weight lr.ne' support zero.1 first.1 zero.2 first.2
  have right := node_weight lr.ne (support.mono fun _ h => h.symm) zero.1 first.1
    (zero.2.trans (add_comm u v)) (first.2.trans (add_comm (u*l) (v*r)))
  exact ⟨l,r,u,v,lp,lr,up,vp,total,factor,free,support,left,right⟩

end UV.PhotonJacobi
