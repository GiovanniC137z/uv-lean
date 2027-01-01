import UV.RestShellFiveCoordinates
import UV.MeasuredFinishPair
import UV.DiracDensityAlgebra
import UV.ContinueNormalLegProfile
import UV.FiniteHeatNonrational

/-! Collinear density on a single reconstructed sector-plane in natural units.
The positive scalar shell root is the magnitude of the axial geo-momentum.
The two signs below index Dirac bands, not sectors or pole prescriptions. -/
noncomputable section
namespace UV.EditionMoment
open Filter Real UV.RestShell
open scoped Topology

def ω (m p : ℝ) := √(m^2+p^2)
def ratio (m p k : ℝ) := (m^2+p*k)/(ω m p*ω m k)
def elastic (m p k : ℝ) := 2*m^2+2*p*k-2*(ω m p*ω m k)
def pair (m p k : ℝ) := 2*m^2+2*p*k+2*(ω m p*ω m k)

def B (h : ℝ → ℂ) (m p k : ℝ) :=
  (1+ratio m p k)/2*‖h (elastic m p k)‖^2 +
  (1-ratio m p k)/2*‖h (pair m p k)‖^2

def C (h : ℝ → ℂ) (m p q : ℝ) := B h m p (p-q) - B h m p (p+q)

variable {m : ℝ} {h : ℝ → ℂ}

private theorem product (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p => ω m p * ω m (c*p) - c*p^2) atTop
      (𝓝 (m^2*(1+c^2)/(2*c))) := by
  have v : Tendsto (fun p : ℝ => m^2 / p^2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_div_atTop _
  have t := ((v.add_const (1+c^2)).const_mul (m^2)).div
    ((((v.add_const 1).sqrt).mul (v.add_const (c^2)).sqrt).add_const c)
    (by simp only [zero_add, sqrt_one, one_mul, sqrt_sq hc.le]; positivity)
  simp only [zero_add, sqrt_one, one_mul, sqrt_sq hc.le, ← two_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have a (u : ℝ) : √(m^2 / p^2 + u^2) = ω m (u*p) / p := by
    rw [show m^2/p^2 + u^2 = (m^2+(u*p)^2)/p^2 by field_simp,
      sqrt_div (by positivity), sqrt_sq hp.le, ω]
  have a₁ : √(m^2 / p^2 + 1) = ω m p / p := by simpa using a 1
  simp only [Pi.div_apply]
  rw [a₁, a c, div_eq_iff (by unfold ω; positivity : ω m p / p * (ω m (c*p) / p) + c ≠ 0)]
  have j : (ω m p * ω m (c*p))^2 = (m^2+p^2)*(m^2+(c*p)^2) := by
    rw [mul_pow,ω,ω,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  rw [mul_comm c p] at j
  linear_combination -j


private theorem ω_le (m p : ℝ) : |p| ≤ ω m p :=
  (sqrt_sq_eq_abs p).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m)))

private theorem β_limit (hm : 0<m) {c : ℝ} (hc : 0<c) :
    Tendsto (fun p => ratio m p (c*p)) atTop (𝓝 1) := by
  have big : Tendsto (fun p => ω m p * ω m (c*p)) atTop atTop := by
    apply tendsto_atTop_mono _ ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hc)
    intro p
    rw [show c*p^2=|p| * |c*p| by rw [abs_mul,abs_of_pos hc,←mul_assoc,mul_comm |p| c,
      mul_assoc,←sq,sq_abs]]
    exact mul_le_mul (ω_le _ _) (ω_le _ _) (abs_nonneg _) (sqrt_nonneg _)
  have t := ((product hm hc).const_sub (m^2)).div_atTop big
  have t' := t.const_add 1
  rw [add_zero] at t'
  refine t'.congr' ?_
  filter_upwards with p
  have pos : 0 < ω m p * ω m (c*p) := by unfold ω; positivity
  unfold ratio
  rw [add_div_eq_mul_add_div _ _ pos.ne']
  ring

theorem scaled_limit (hm : 0<m) (contin : Continuous h) (upper : Tendsto h atTop (𝓝 0))
    {c : ℝ} (hc : 0<c) :
    Tendsto (fun p => B h m p (c*p)) atTop (𝓝 (‖h (-(m^2)*((1-c)^2/c))‖^2)) := by
  have ep : Tendsto (fun p => elastic m p (c*p)) atTop (𝓝 (-(m^2)*((1-c)^2/c))) := by
    convert ((product hm hc).const_mul 2).const_sub (2*m^2) using 1
    · ext p; unfold elastic; ring
    · congr 1; field_simp; ring
  have en : Tendsto (fun p => pair m p (c*p)) atTop atTop := by
    apply tendsto_atTop_mono _ ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (show 0 < 2*c by positivity))
    intro p
    unfold pair
    nlinarith only [sq_nonneg m, mul_nonneg (show 0 ≤ ω m p from sqrt_nonneg _)
      (show 0 ≤ ω m (c*p) from sqrt_nonneg _)]
  have t := β_limit hm hc
  have tm := ((t.const_add 1).div_const 2).mul (((contin.tendsto _).comp ep).norm.pow 2)
  have tp := ((t.const_sub 1).div_const 2).mul ((upper.comp en).norm.pow 2)
  simpa [B,Function.comp_def] using tm.add tp

private theorem ω_atTop (m : ℝ) : Tendsto (ω m) atTop atTop :=
  tendsto_atTop_mono (fun p => (le_abs_self p).trans (ω_le m p)) tendsto_id

private theorem resting (hm : 0<m) (upper : Tendsto h atTop (𝓝 0))
    (lower : Tendsto h atBot (𝓝 0)) :
    Tendsto (fun p => B h m p 0) atTop (𝓝 0) := by
  have a : Tendsto (fun p => ω m p * ω m 0) atTop atTop :=
    (ω_atTop m).atTop_mul_const (by unfold ω; positivity)
  have b : Tendsto (fun p => ratio m p 0) atTop (𝓝 0) := by
    simpa [ratio] using a.const_div_atTop (m^2)
  have pn : Tendsto (fun p => pair m p 0) atTop atTop := by
    simpa [pair] using (tendsto_const_nhds (x := 2*m^2)).add_atTop (a.const_mul_atTop zero_lt_two)
  have mn : Tendsto (fun p => elastic m p 0) atTop atBot := by
    simpa [elastic,sub_eq_add_neg,Function.comp_def] using
      (tendsto_const_nhds (x := 2*m^2)).add_atBot (tendsto_neg_atTop_atBot.comp (a.const_mul_atTop zero_lt_two))
  have tm := ((b.const_add 1).div_const 2).mul ((lower.comp mn).norm.pow 2)
  have tp := ((b.const_sub 1).div_const 2).mul ((upper.comp pn).norm.pow 2)
  simpa [B,Function.comp_def] using tm.add tp

theorem diagonal_limit (hm : 0<m) (contin : Continuous h)
    (upper : Tendsto h atTop (𝓝 0)) (lower : Tendsto h atBot (𝓝 0)) :
    Tendsto (fun p => C h m p p) atTop (𝓝 (-(‖h (-(m^2)/2)‖^2))) := by
  have d := (resting hm upper lower).sub (scaled_limit hm contin upper (show (0:ℝ)<2 by norm_num))
  rw [show -(m^2)*((1-(2:ℝ))^2/2) = -(m^2)/2 by ring] at d
  simpa [C, two_mul, div_eq_mul_inv] using d


private theorem signal (m L : ℝ) : Continuous (fun s : ℝ =>
    (chargedFactor L m (s/(4*m^2)) : ℂ)) := by
  apply Complex.continuous_ofReal.comp
  unfold chargedFactor DiracTransfer.ballMark
  apply Complex.continuous_re.comp
  apply normal_shell_characteristic_continuous.comp
  apply (show Continuous (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) from ?_).comp
  · fun_prop
  · rw [show (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) =
        fun u : ℝ => u • EuclideanSpace.single (0:Fin 248) (1:ℝ) by
          ext u i; by_cases h : i=0 <;> simp [EuclideanSpace.single_apply,h]]
    exact continuous_id.smul continuous_const

private theorem signal_decay {L : ℝ} (hm : 0<m) (hL : 0<L) {l : Filter ℝ}
    (far : Tendsto (fun s => |s|) l atTop) :
    Tendsto (fun s : ℝ => (chargedFactor L m (s/(4*m^2)) : ℂ)) l (𝓝 0) := by
  obtain ⟨A,_,bound⟩ := charged_factor_decay hL hm
  have hτ : Tendsto (fun s => |s/(4*m^2)|) l atTop := by
    simpa only [abs_div,abs_of_pos (by positivity : 0 < 4*m^2)] using
      far.atTop_div_const (show 0 < 4*m^2 by positivity)
  have x := (tendsto_const_nhds (x := (1:ℝ))).add_atTop
    (hτ.const_mul_atTop (show 0 < L*m by positivity))
  have y := (tendsto_rpow_atTop (show 0 < (249:ℝ)/2 by norm_num)).comp x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (y.const_div_atTop A)
  filter_upwards [hτ.eventually_ge_atTop 2] with s hs
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact bound _ hs

theorem native_diagonal {L : ℝ} (hm : 0<m) (hL : 0<L) (nat : m*L=1) :
    let g := fun s : ℝ => (chargedFactor L m (s/(4*m^2)) : ℂ)
    Tendsto (fun p => C g m p p) atTop (𝓝 (-(‖g (-(m^2)/2)‖^2))) ∧
    g (-(m^2)/2) = (DiracTransfer.ballMark (3/4) : ℂ) ∧ -(‖g (-(m^2)/2)‖^2) < 0 := by
  intro g
  have low : Tendsto (fun s : ℝ => |s|) atBot atTop :=
    tendsto_atTop_mono (fun s => neg_le_abs s) tendsto_neg_atBot_atTop
  have eval : g (-(m^2)/2) = (DiracTransfer.ballMark (3/4) : ℂ) := by
    unfold g chargedFactor
    rw [show -(m^2)/2/(4*m^2)=-(1:ℝ)/8 by field_simp;ring]
    rw [show -(1:ℝ)/8*(-1/8-1) = (3/8:ℝ)^2 by norm_num,sqrt_sq (by norm_num),
        show 2*L*m*(3/8:ℝ)=3/4 by linear_combination 3/4*nat]
  refine ⟨diagonal_limit hm (signal _ _) (signal_decay hm hL tendsto_abs_atTop_atTop)
    (signal_decay hm hL low),eval,?_⟩
  rw [eval,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact neg_neg_of_pos (sq_pos_of_pos (by linarith [MeasuredFinish.mark_lower (3/4)]))


private theorem ratio_bound (hm : 0<m) (p k : ℝ) : |ratio m p k| ≤ 2 := by
  have mass (x : ℝ) : m ≤ ω m x :=
    (sqrt_sq hm.le).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg x)))
  have prod := mul_le_mul (mass p) (mass k) hm.le (hm.le.trans (mass p))
  have prod' := mul_le_mul (ω_le m p) (ω_le m k) (abs_nonneg _) (sqrt_nonneg _)
  have pos : 0 < ω m p * ω m k := mul_pos (hm.trans_le (mass p)) (hm.trans_le (mass k))
  rw [ratio, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith [sq m]

theorem B_decay (hm : 0<m) (upper : Tendsto h atTop (𝓝 0))
    (lower : Tendsto h atBot (𝓝 0)) (p : ℝ) {κ : ℝ → ℝ}
    (far : Tendsto (fun q => |κ q|) atTop atTop) :
    Tendsto (fun q => B h m p (κ q)) atTop (𝓝 0) := by
  have gap : 0 < ω m p - |p| := by
    apply sub_pos.mpr
    rw [ω,←sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg p) (by linarith [sq_pos_of_pos hm])
  have v := far.const_mul_atTop (show 0 < 2*(ω m p-|p|) by positivity)
  have ple : Tendsto (fun q => pair m p (κ q)) atTop atTop := by
    refine tendsto_atTop_mono ?_ v
    intro q
    have b := neg_abs_le (p*(κ q))
    rw [abs_mul] at b
    unfold pair
    linarith [sq_nonneg m, mul_le_mul_of_nonneg_left (ω_le m (κ q)) (show 0 ≤ ω m p from sqrt_nonneg _)]
  have ele : Tendsto (fun q => elastic m p (κ q)) atTop atBot := by
    have x := (tendsto_const_nhds (x:=2*m^2)).add_atBot (tendsto_neg_atTop_atBot.comp v)
    refine tendsto_atBot_mono ?_ x
    intro q
    have b := le_abs_self (p*(κ q))
    rw [abs_mul] at b
    change elastic m p (κ q) ≤ 2*m^2 + -(2*(ω m p-|p|)*|κ q|)
    unfold elastic
    linarith [mul_le_mul_of_nonneg_left (ω_le m (κ q)) (show 0 ≤ ω m p from sqrt_nonneg _)]
  have e := ((lower.comp ele).norm.pow 2).const_mul 2
  have a := ((upper.comp ple).norm.pow 2).const_mul 2
  have z := e.add a
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow,mul_zero,zero_add] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ z
  intro q
  have r := abs_le.mp (ratio_bound hm p (κ q))
  rw [Real.norm_eq_abs, B]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖h (elastic m p (κ q))‖),
    abs_of_nonneg (sq_nonneg ‖h (pair m p (κ q))‖)]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (sq_nonneg _))

/-- Both ordered returns decay at every fixed incoming momentum. -/
theorem transfer_decay (hm : 0<m) (upper : Tendsto h atTop (𝓝 0))
    (lower : Tendsto h atBot (𝓝 0)) (p : ℝ) :
    Tendsto (C h m p) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x:= -p)).add_atTop (tendsto_id (x:= (atTop:Filter ℝ)))
  have b := (tendsto_const_nhds (x:= p)).add_atTop (tendsto_id (x:= (atTop:Filter ℝ)))
  have v := (B_decay hm upper lower p (κ:=fun q => p-q)
    (tendsto_atTop_mono (fun q => by
      change -p+q≤|p-q|
      linarith [neg_le_abs (p-q)]) a)).sub
    (B_decay hm upper lower p (κ:=fun q => p+q)
    (tendsto_atTop_mono (fun q => le_abs_self (p+q)) b))
  simpa [C] using v

/-- Locality at equal time would make each fixed-p Fourier commutator a
polynomial. Combining this premise with decay forces both collinear limits
to agree. No band is dropped before taking the large-p limit. -/
theorem collinear_restriction (hm : 0<m) (contin : Continuous h)
    (upper : Tendsto h atTop (𝓝 0)) (lower : Tendsto h atBot (𝓝 0))
    (polynomial : ∀ p, ∃ P : Polynomial ℂ, ∀ q : ℝ, P.eval (q:ℂ) = (C h m p q : ℂ))
    {α : ℝ} (ha : 0<α) (hb : α<1) :
    ‖h (-(m^2)*(α^2/(1-α)))‖^2 = ‖h (-(m^2)*(α^2/(1+α)))‖^2 := by
  have eq (p : ℝ) : B h m p ((1-α)*p) = B h m p ((1+α)*p) := by
    obtain ⟨P,hp⟩ := polynomial p
    have poly : P=0 := complex_polynomial_zero_of_real_ray_decay P (by
      simp only [hp]
      simpa using (Complex.continuous_ofReal.tendsto 0).comp (transfer_decay hm upper lower p))
    have zero := hp (α*p)
    rw [poly,Polynomial.eval_zero,eq_comm,Complex.ofReal_eq_zero] at zero
    rw [sub_mul,add_mul,one_mul]
    exact sub_eq_zero.mp zero
  have a := scaled_limit hm contin upper (show 0<1-α by linarith)
  have b := scaled_limit hm contin upper (show 0<1+α by linarith)
  have out := tendsto_nhds_unique (a.congr' (Eventually.of_forall eq)) b
  rwa [show 1-(1-α)=α by ring,show 1-(1+α)= -α by ring,neg_sq] at out

end UV.EditionMoment
