import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

noncomputable section
namespace UV.PairTranslation
open MeasureTheory Complex
open scoped Interval ComplexConjugate InnerProductSpace

/-- A continuous phase on the real line is differentiable. Integrating over
one short interval avoids assuming differentiability of the unitaries. -/
theorem line_character (c : ℝ → ℂ) (hc : Continuous c) (h0 : c 0 = 1)
    (ha : ∀ x y, c (x+y) = c x * c y) (hn : ∀ x, ‖c x‖ = 1) :
    ∃ d : ℝ, ∀ t : ℝ, c t = exp (I * (t*d : ℝ)) := by
  let F := fun t : ℝ => ∫ u in (0:ℝ)..t, c u
  have hF (x : ℝ) : HasDerivAt F (c x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨b,hb⟩ : ∃ b, F b ≠ 0 := by
    by_contra! h
    have e : F = fun _ => 0 := funext h
    have hd := hF 0
    rw [e,h0] at hd
    exact one_ne_zero (hd.unique (hasDerivAt_const _ _))
  let z := (c b - 1) / F b
  have df (x : ℝ) : HasDerivAt c (c x * z) x := by
    have eq : c = fun y => (F (y+b) - F y) / F b := by
      funext y
      unfold F
      rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
      have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=b) c y
      simp only [add_zero,ha,intervalIntegral.integral_const_mul] at h
      rw [← h, mul_div_cancel_right₀ _ hb]
    have hd := (((hF (x+b)).scomp x ((hasDerivAt_id' x).add_const b)).sub (hF x)).div_const (F b)
    nth_rw 1 [eq]
    apply hd.congr_deriv
    rw [ha]
    dsimp [z]
    ring
  let g := fun x : ℝ => c x * exp (-(x:ℂ)*z)
  have dg (x : ℝ) : HasDerivAt g 0 x := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).neg.mul_const z).cexp
    apply ((df x).mul h).congr_deriv
    simp
    ring
  have ce (x : ℝ) : c x = exp ((x:ℂ)*z) := by
    have he := is_const_of_deriv_eq_zero (fun u => (dg u).differentiableAt)
      (fun u => (dg u).deriv) x 0
    simp [g,h0,exp_neg] at he
    exact (div_eq_iff (exp_ne_zero _)).mp (by rw [div_eq_mul_inv]; exact he) |>.trans (one_mul _)
  have hz := hn 1
  rw [ce,ofReal_one,one_mul,norm_exp,Real.exp_eq_one_iff] at hz
  refine ⟨z.im,fun x => ?_⟩
  rw [ce,show z = z.im * I by apply Complex.ext <;> simp [hz] ]
  congr 1
  simp
  ring

abbrev Space := Fin 3 → ℝ

theorem spatial_character (c : Space → ℂ) (hc : Continuous c) (h0 : c 0 = 1)
    (ha : ∀ x y, c (x+y) = c x * c y) (hn : ∀ x, ‖c x‖ = 1) :
    ∃ d : Space, ∀ a, c a = exp (I * (a ⬝ᵥ d : ℝ)) := by
  have line (i : Fin 3) := line_character (fun t => c (Pi.single i t))
    (hc.comp (by unfold Pi.single; fun_prop)) (by simpa using h0)
    (fun x y => by dsimp only; rw [Pi.single_add,ha]) (fun t => hn _)
  choose d hd using line
  dsimp only at hd
  refine ⟨d,fun a => ?_⟩
  have sum (s : Finset (Fin 3)) :
      c (∑ i ∈ s, Pi.single i (a i)) = exp (I * (↑(∑ i ∈ s, a i*d i) : ℂ)) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,ha,ih,hd,ofReal_add,mul_add,exp_add]
  have e : ∑ i, Pi.single i (a i) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [e,dotProduct] using sum Finset.univ

variable {H K P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]

/-- The two free translation representations are strongly continuous.
The tensor product is tested on pure tensors, so this also works in a
completed pair space. V and W are the two one-body unitaries. -/
theorem opposite_shifts (A : Space → H ≃ₗᵢ[ℂ] H) (B : Space → K ≃ₗᵢ[ℂ] K)
    (V : H ≃ₗᵢ[ℂ] H) (W : K ≃ₗᵢ[ℂ] K)
    (tensor : H → K → P)
    (ip : ∀ u v x y, ⟪tensor u v, tensor x y⟫_ℂ = ⟪u,x⟫_ℂ * ⟪v,y⟫_ℂ)
    (b0 : ∀ y, B 0 y = y)
    (add : ∀ a b x, A (a+b) x = A a (A b x))
    (strong : ∀ y, Continuous fun a => B a y)
    (x₀ : H) (y₀ : K) (hx : ‖x₀‖=1) (hy : ‖y₀‖=1)
    (comm : ∀ a x y, tensor (A a (V x)) (B a (W y)) = tensor (V (A a x)) (W (B a y))) :
    ∃ d : Space, ∀ a,
      (∀ x, V.symm (A a (V x)) = exp (I * (a ⬝ᵥ d : ℝ)) • A a x) ∧
      (∀ y, W.symm (B a (W y)) = exp (-(I * (a ⬝ᵥ d : ℝ))) • B a y) := by
  let c := fun a => ⟪B a (W y₀), W (B a y₀)⟫_ℂ
  have hc : Continuous c := (strong (W y₀)).inner (W.continuous.comp (strong y₀))
  have unitK (a) : ⟪B a (W y₀),B a (W y₀)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [hy]
  have unitH (a) : ⟪V (A a x₀),V (A a x₀)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [hx]
  have left (a x) : A a (V x) = c a • V (A a x) := by
    apply ext_inner_left ℂ
    intro u
    have h := congrArg (fun p => ⟪tensor u (B a (W y₀)),p⟫_ℂ) (comm a x y₀)
    dsimp only at h
    rw [ip,ip,unitK,mul_one] at h
    rw [inner_smul_right,h,mul_comm]
  have norm (a) : ‖c a‖ = 1 := by
    have h := congrArg Norm.norm (left a x₀)
    simpa [norm_smul,hx] using h.symm
  have h0 : c 0 = 1 := by
    simpa [c,b0] using unitK 0
  have ha (a b) : c (a+b) = c a * c b := by
    have nz : V (A a (A b x₀)) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      simp [hx]
    apply smul_left_injective ℂ nz
    change c (a+b) • _ = (c a * c b) • _
    rw [← add, ← left,add,left b,map_smul,left a,mul_comm,mul_smul,add]
  obtain ⟨d,hd⟩ := spatial_character c hc h0 ha norm
  refine ⟨d,fun a => ⟨fun x => ?_, fun y => ?_⟩⟩
  · rw [left,hd,map_smul,LinearIsometryEquiv.symm_apply_apply]
  · have right : B a (W y) = (c a)⁻¹ • W (B a y) := by
      apply ext_inner_left ℂ
      intro v
      have h := congrArg (fun p => ⟪tensor (V (A a x₀)) v,p⟫_ℂ) (comm a x₀ y)
      dsimp only at h
      rw [ip,ip,left,inner_smul_right,unitH,mul_one,one_mul] at h
      rw [inner_smul_right,← h,inv_mul_cancel_left₀ (by rw [hd]; exact exp_ne_zero _)]
    rw [right,hd,map_smul,LinearIsometryEquiv.symm_apply_apply,exp_neg]

/-- A nonzero character gives two unit test vectors whose squared
displacements sum to four. No packet support regularity is needed. -/
theorem shift_gap (A : Space → H ≃ₗᵢ[ℂ] H)
    (V : H ≃ₗᵢ[ℂ] H) (W : K ≃ₗᵢ[ℂ] K)
    (tensor : H → K → P)
    (ip : ∀ u v x y, ⟪tensor u v, tensor x y⟫_ℂ = ⟪u,x⟫_ℂ * ⟪v,y⟫_ℂ)
    (U : P →L[ℂ] P) (act : ∀ x y, U (tensor x y) = tensor (V x) (W y))
    (x : H) (y : K) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (d : Space) (hd : d ≠ 0)
    (shift : ∀ a u, V.symm (A a (V u)) = exp (I * (a ⬝ᵥ d : ℝ)) • A a u) :
    Real.sqrt 2 ≤ ‖U - 1‖ := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let a : Space := Pi.single i (Real.pi / d i)
  have flip : V (A a x) = - A a (V x) := by
    have h := shift a x
    rw [show a ⬝ᵥ d = Real.pi by unfold a; rw [single_dotProduct,div_mul_cancel₀ _ hi],
      mul_comm,exp_pi_mul_I,neg_one_smul] at h
    have hh := congrArg V h
    rw [LinearIsometryEquiv.apply_symm_apply,map_neg] at hh
    rw [hh,neg_neg]
  have unit (u : H) (v : K) (hu : ‖u‖=1) (hv : ‖v‖=1) : ‖tensor u v‖=1 := by
    have h := ip u v u v
    simp only [inner_self_eq_norm_sq_to_K,hu,hv,RCLike.ofReal_one,one_pow,mul_one] at h
    have hh : ‖tensor u v‖^2=1 := by
      apply Complex.ofReal_injective
      rw [ofReal_pow,ofReal_one]
      exact h
    nlinarith [norm_nonneg (tensor u v)]
  have bound (u : H) (hu : ‖u‖=1) :
      1 - 2 * (⟪V u,u⟫_ℂ * ⟪W y,y⟫_ℂ).re + 1 ≤ ‖U - 1‖^2 := by
    have h := (U-1).le_opNorm (tensor u y)
    rw [unit _ _ hu hy,mul_one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,act] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq (𝕜:=ℂ),unit _ _ hu hy,unit _ _ (by simpa using hu) (by simpa using hy),
      ip,one_pow] at hh
    exact hh
  have hb := bound (A a x) (by simpa using hx)
  rw [flip,inner_neg_left,LinearIsometryEquiv.inner_map_map,neg_mul,neg_re] at hb
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith [bound x hx]⟩)

end UV.PairTranslation
