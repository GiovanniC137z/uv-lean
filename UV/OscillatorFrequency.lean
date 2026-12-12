import UV.Convergence
import UV.ContinueTwoBandSpectralIntegral
import UV.ContinueRigidSphereRadial
import Mathlib.MeasureTheory.Function.L2Space

/-! Absolute square of the two-clock propagator kernel. Use the Hilbert–
Schmidt kernel norm on the product of photon and normal momentum spaces. -/
noncomputable section
open Real MeasureTheory Set UV.SectorPlane
namespace UV.Oscillator

def row (ν r a : ℝ) (z : ℂ) :=
  (√(2*a):ℂ)*z/((√((ν^2+r^2)*(ν^2+a^2)):ℝ):ℂ)

theorem row_sq (ν r : ℝ) {a : ℝ} (ha : 0<a) (z : ℂ) :
    ‖row ν r a z‖^2 = (2*a*‖z‖^2)/((ν^2+r^2)*(ν^2+a^2)) := by
  rw [row,norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq_sqrt (by positivity),sq_sqrt (by positivity)]

theorem row_bound (ν : ℝ) {r a : ℝ} (hr : 0<r) (ha : 0<a) (z : ℂ) :
    ‖row ν r a z‖^2 ≤ ‖row 0 r a z‖^2 ∧
    ‖row 0 r a z‖^2 = 2*(‖z‖^2/a)/r^2 := by
  rw [row_sq _ _ ha,row_sq _ _ ha,zero_pow (by decide : 2≠0),zero_add,zero_add]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr <;> simp [sq_nonneg]
  · field_simp

theorem row_integral {r a : ℝ} (hr : 0<r) (ha : 0<a) (z : ℂ) :
    Integrable (fun ν => ‖row ν r a z‖^2) ∧
    (∫ ν, ‖row ν r a z‖^2) = 2*π*(‖z‖^2/(r+a))/r := by
  obtain ⟨hi,he⟩ := twoBand_cauchy_convolution hr ha 0
  simp only [add_zero,zero_pow (by decide : 2≠0)] at hi he
  have eq : (fun ν => ‖row ν r a z‖^2) =
      (fun ν => 2*a*‖z‖^2*(1/((ν^2+r^2)*(ν^2+a^2)))) := by
    funext ν;rw [row_sq _ _ ha];ring
  rw [eq,integral_const_mul,he]
  refine ⟨hi.const_mul _,?_⟩
  field_simp

def kernel (ε : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (ν : ℝ) (z : Spatial × ℝ) :=
  row ν ‖z.1‖ (ε z.2) (v ‖z.1‖ z.2)

def budget (ε : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (r : ℝ) := ∫ p, ‖v r p‖^2/ε p
def A (ε : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (ν : ℝ) := ∫ z, ‖kernel ε v ν z‖^2

variable {ε : ℝ → ℝ} {v : ℝ → ℝ → ℂ}

theorem punctured : ∀ᵐ k : Spatial, k ≠ 0 := by
  simp [ae_iff]

theorem base {n : ℕ} (hp : ∀ p, 0<ε p) (hm : Measurable ε) (mv : Measurable (Function.uncurry v))
    (hi : ∀ r>0, Integrable (fun p => ‖v r p‖^2/ε p))
    (hb : Integrable (fun k : Spatial => budget ε v ‖k‖/‖k‖^n)) :
    Integrable (fun z : Spatial × ℝ => ‖v ‖z.1‖ z.2‖^2/ε z.2/‖z.1‖^n) := by
  have m : Measurable (fun z : Spatial × ℝ => v ‖z.1‖ z.2) :=
    mv.comp (measurable_fst.norm.prodMk measurable_snd)
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;fun_prop)).mpr
  constructor
  · filter_upwards [punctured] with k hk
    exact (hi _ (norm_pos_iff.mpr hk)).div_const _
  · apply hb.norm.congr
    filter_upwards [punctured] with k hk
    unfold budget
    rw [←integral_div]
    have hn (p) : 0 ≤ ‖v ‖k‖ p‖^2/ε p/‖k‖^n := by have := hp p;positivity
    rw [Real.norm_of_nonneg (integral_nonneg hn)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => (Real.norm_of_nonneg (hn p)).symm

theorem meas (hm : Measurable ε) (mv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (kernel ε v)) := by
  have h : Measurable (fun z : ℝ × Spatial × ℝ => v ‖z.2.1‖ z.2.2) :=
    mv.comp (measurable_snd.fst.norm.prodMk measurable_snd.snd)
  unfold Function.uncurry kernel row
  fun_prop


theorem zero_row (hp : ∀ p, 0<ε p) (hm : Measurable ε) (mv : Measurable (Function.uncurry v))
    (hi : ∀ r>0, Integrable (fun p => ‖v r p‖^2/ε p))
    (hb : Integrable (fun k : Spatial => budget ε v ‖k‖/‖k‖^2)) :
    Integrable (fun z => ‖kernel ε v 0 z‖^2) ∧
    A ε v 0 = 2*∫ k : Spatial, budget ε v ‖k‖/‖k‖^2 := by
  have h := base hp hm mv hi hb
  have hz : (fun z => ‖kernel ε v 0 z‖^2) =ᵐ[volume]
      fun z => 2*(‖v ‖z.1‖ z.2‖^2/ε z.2/‖z.1‖^2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae punctured] with z hne
    rw [kernel,(row_bound 0 (norm_pos_iff.mpr hne) (hp z.2) (v ‖z.1‖ z.2)).2]
    ring
  have hu := (h.const_mul (2:ℝ)).congr hz.symm
  refine ⟨hu,?_⟩
  rw [A,integral_congr_ae hz,integral_const_mul,Measure.volume_eq_prod,integral_prod _ h]
  simp only [budget,integral_div]

theorem hs (hp : ∀ p, 0<ε p) (hm : Measurable ε) (mv : Measurable (Function.uncurry v))
    (hi : ∀ r>0, Integrable (fun p => ‖v r p‖^2/ε p))
    (hb : Integrable (fun k : Spatial => budget ε v ‖k‖/‖k‖^2)) (ν : ℝ) :
    Integrable (fun z => ‖kernel ε v ν z‖^2) ∧ A ε v ν ≤ A ε v 0 ∧
    A ε v 0 = 2*∫ k : Spatial, budget ε v ‖k‖/‖k‖^2 := by
  obtain ⟨hu,h₀⟩ := zero_row hp hm mv hi hb
  have hle : ∀ᵐ z ∂volume, ‖kernel ε v ν z‖^2 ≤ ‖kernel ε v 0 z‖^2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae punctured] with z hne
    exact (row_bound ν (norm_pos_iff.mpr hne) (hp z.2) (v ‖z.1‖ z.2)).1
  have hh : Measurable (kernel ε v ν) := by
    have m : Measurable (fun z : Spatial × ℝ => v ‖z.1‖ z.2) :=
      mv.comp (measurable_fst.norm.prodMk measurable_snd)
    unfold kernel row
    fun_prop
  have ht : Integrable (fun z => ‖kernel ε v ν z‖^2) := by
    refine Integrable.mono' hu (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [hle] with z h'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h'
  exact ⟨ht,
    integral_mono_ae ht hu hle,h₀⟩

theorem clock (hp : ∀ p, 0<ε p) (hm : Measurable ε) (mv : Measurable (Function.uncurry v))
    (hi : ∀ r>0, Integrable (fun p => ‖v r p‖^2/ε p))
    (hb : Integrable (fun k : Spatial => budget ε v ‖k‖/‖k‖^1)) :
    Integrable (A ε v) ∧
    (∫ ν, A ε v ν)/(2*π) =
      ∫ k : Spatial, (∫ p, ‖v ‖k‖ p‖^2/(‖k‖+ε p))/‖k‖ := by
  have h := base hp hm mv hi hb
  let G := fun z : Spatial × ℝ => ‖v ‖z.1‖ z.2‖^2/(‖z.1‖+ε z.2)/‖z.1‖
  have hg : Integrable G := by
    have m : Measurable (fun z : Spatial × ℝ => v ‖z.1‖ z.2) :=
      mv.comp (measurable_fst.norm.prodMk measurable_snd)
    apply h.mono' (by apply Measurable.aestronglyMeasurable;unfold G;fun_prop)
    filter_upwards with z
    have := hp z.2
    rw [Real.norm_of_nonneg (by unfold G;positivity : 0≤G z),pow_one]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) this
      (le_add_of_nonneg_left (norm_nonneg _))) (norm_nonneg _)
  let F := fun z : ℝ × Spatial × ℝ => ‖kernel ε v z.1 z.2‖^2
  have eq : ∀ᵐ z : Spatial × ℝ ∂volume,
      Integrable (fun ν => F (ν,z)) ∧ (∫ ν, F (ν,z)) = 2*π*G z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae punctured] with z hne
    obtain ⟨ia,ib⟩ := row_integral (norm_pos_iff.mpr hne) (hp z.2) (v ‖z.1‖ z.2)
    exact ⟨ia,ib.trans (by unfold G;ring)⟩
  have hF : Integrable F := by
    apply (integrable_prod_iff' ((((meas hm mv).norm).pow_const 2).aestronglyMeasurable)).mpr
    refine ⟨eq.mono (fun _ h' => h'.1), (hg.const_mul (2*π)).congr ?_⟩
    filter_upwards [eq] with z he
    change 2*π*G z = ∫ ν, ‖F (ν,z)‖
    rw [←he.2]
    exact integral_congr_ae (ae_of_all _ fun _ => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  refine ⟨hF.integral_prod_left,?_⟩
  change (∫ ν, ∫ z, F (ν,z))/(2*π) = _
  rw [integral_integral_swap hF,integral_congr_ae (eq.mono (fun _ h' => h'.2)),
    integral_const_mul,mul_div_cancel_left₀ _ (by positivity),
    Measure.volume_eq_prod,integral_prod _ hg]
  simp only [G,integral_div]



/-- The stronger transit bound gives the two spatial integrability
requirements in the clock estimates and all polynomial moments. -/
theorem spatial {L I : ℝ} (hl : 0<L) (hi : 0≤I)
    {b : ℝ → ℝ} (hm : Measurable b) (hn : ∀ r>0, 0≤b r)
    (hs : ∀ r>0, b r ≤ L)
    (ht : ∀ r>0, 1 ≤ L*r → b r ≤ 4*L*exp (-(L*r)/2)*(((L*r)^2)⁻¹+I*((L*r)^4)⁻¹))
    {n : ℕ} (h : n ≤ 2) (j : ℕ) :
    Integrable (fun k : Spatial => ‖k‖^j * (b ‖k‖/‖k‖^n)) := by
  let C := L*exp (1/2)+4*L*(1+I)
  have bound (r : ℝ) (hr : 0<r) : b r ≤ C*exp (-(L/2*r)) := by
    rw [show -(L/2*r)=-(L*r)/2 by ring]
    by_cases hu : 1≤L*r
    · apply (ht r hr hu).trans
      rw [mul_right_comm (4*L)]
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu' (i : ℕ) : ((L*r)^i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu)
      exact add_le_add (hu' 2) (mul_le_of_le_one_right hi (hu' 4))
    · apply (hs r hr).trans
      unfold C
      rw [add_mul,mul_assoc L,←exp_add]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_mul_of_one_le_right hl.le (one_le_exp_iff.mpr (by linarith))
  rw [integrable_fun_norm_addHaar (E:=Spatial) volume (f:=fun r : ℝ => r^j*(b r/r^n))]
  have hh := (UV.integrable_norm_pow_exp (E:=ℝ) (μ:=volume) (half_pos hl) (2-n+j)).const_mul C
  simp only [smul_eq_mul,finrank_euclideanSpace_fin,Nat.reduceSub]
  apply hh.integrableOn.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0<r := hr
  have hb := hn r hp
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp.le,pow_add,pow_sub₀ _ hp.ne' h]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (bound r hp) (by positivity))
      (by positivity : 0 ≤ r^j)) (sq_nonneg r)).trans_eq (by ring)



theorem covariance_factors {r a : ℝ} (hr : 0<r) (ν : ℝ) (z : ℂ) :
    ((√((ν^2+r^2)⁻¹) : ℂ) * ((√(2*a):ℂ)*z)) * (√((ν^2+a^2)⁻¹):ℂ) = row ν r a z := by
  rw [row,sqrt_mul (by positivity : 0≤ν^2+r^2),sqrt_inv,sqrt_inv]
  push_cast
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Full frequency and spatial bounds from a gapped oscillator and
the transit estimate. Use the L² norm of a Hilbert–Schmidt kernel. -/
theorem frequency {L I : ℝ} (hl : 0<L) (hi : 0≤I)
    (hm : Measurable ε) (he : ∀ p, 1/L ≤ ε p)
    (mv : Measurable (Function.uncurry v)) (hv : ∀ r>0, MemLp (v r) 2 volume)
    (hs : ∀ r>0, budget ε v r ≤ L)
    (ht : ∀ r>0, 1 ≤ L*r →
      budget ε v r ≤ 4*L*exp (-(L*r)/2)*(((L*r)^2)⁻¹+I*((L*r)^4)⁻¹)) :
    (∀ ν, Integrable (fun z => ‖kernel ε v ν z‖^2) ∧ A ε v ν ≤ A ε v 0) ∧
    A ε v 0 = 2*(∫ k : Spatial, budget ε v ‖k‖/‖k‖^2) ∧
    Integrable (A ε v) ∧
    (∫ ν, A ε v ν)/(2*π) =
      ∫ k : Spatial, (∫ p, ‖v ‖k‖ p‖^2/(‖k‖+ε p))/‖k‖ := by
  have hp (p) := lt_of_lt_of_le (by positivity : 0<1/L) (he p)
  have mb : Measurable (budget ε v) := by
    have m : Measurable (fun z : ℝ × ℝ => ‖v z.1 z.2‖^2/ε z.2) :=
      (mv.norm.pow_const (2:ℕ)).div (hm.comp measurable_snd)
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  have hn (r) (_ : 0<r) : 0≤budget ε v r :=
    integral_nonneg fun p => div_nonneg (sq_nonneg _) (hp p).le
  have hb (n : ℕ) (hn' : n≤2) :
      Integrable (fun k : Spatial => budget ε v ‖k‖/‖k‖^n) := by
    simpa using spatial hl hi mb hn hs ht hn' 0
  have int (r) (hr : 0<r) : Integrable (fun p => ‖v r p‖^2/ε p) := by
    have h₂ := (memLp_two_iff_integrable_sq_norm (hv r hr).aestronglyMeasurable).mp (hv r hr)
    apply (h₂.div_const (1/L)).mono'
    · exact ((hv r hr).aestronglyMeasurable.aemeasurable.norm.pow_const (2:ℕ) |>.div hm.aemeasurable).aestronglyMeasurable
    filter_upwards with p
    have := hp p
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (he p)
  refine ⟨fun ν => ?_,(zero_row hp hm mv int (hb 2 le_rfl)).2,
    clock hp hm mv int (hb 1 (by decide))⟩
  have h := UV.Oscillator.hs hp hm mv int (hb 2 le_rfl) ν
  exact ⟨h.1,h.2.1⟩


end UV.Oscillator
