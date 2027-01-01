import UV.EditionStatic

/-! Sign of the joined angular pole pair. Use the spatial unit sphere
of the fixed copy. The two residues use a bilinear continuation, so
the numerator contains L², with no conjugation on the second factor.
r is the magnitude of the spatial momentum in the pair rest frame. -/
noncomputable section
namespace UV.Joined
open MeasureTheory Filter Real StaticHeat Asymptotics
open scoped Topology

def ω (M r : ℝ) := √(M^2+r^2)
def β (M r : ℝ) := r / ω M r
def S (M r : ℝ) := 4 * ω M r ^ 2
def Z (M a : ℝ) := 2 * M / a
def front (M a r : ℝ) := β M r / (16*π^2*S M r) * (4 * Z M a ^ 2)
def density (M a : ℝ) (μ : Measure Axis) (l : ℝ → Axis → ℝ) (r : ℝ) :=
  front M a r * (∫ u, ((Complex.I * (l r u : ℂ))^2).re ∂μ)

theorem bilinear (M a : ℝ) (μ : Measure Axis) (l : ℝ → Axis → ℝ) (r : ℝ) :
    density M a μ l r = -(front M a r) * ∫ u, l r u ^ 2 ∂μ := by
  simp [density,mul_pow,Complex.I_sq,←Complex.ofReal_pow,integral_neg]

variable {M a b : ℝ} (μ : Measure Axis) [IsProbabilityMeasure μ] (i : Fin 3)

theorem error {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (l : Axis → ℝ) (hl : Measurable l)
    (he : ∀ u : Axis, |l u + r * u.val i * (b/M)| ≤ C*r^3)
    (hm : (∫ u, (u.val i)^2 ∂μ) = 1/3) :
    |(∫ u, l u ^ 2 ∂μ) - (r*(b/M))^2 / 3| ≤ C*(C+2*|b/M|)*r^4 := by
  let p (u : Axis) := r * u.val i * (b/M)
  have hp (u) : |p u| ≤ r*|b/M| := by
    have hu : |u.val i| ≤ 1 := by
      simpa only [Real.norm_eq_abs,u.property] using PiLp.norm_apply_le u.val i
    unfold p
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    gcongr
    exact mul_le_of_le_one_right hr hu
  have h (u) : |l u - p u| ≤ (C+2*|b/M|)*r := by
    have e : C*r^3 ≤ C*r := by
      have h₁ := pow_le_one₀ hr hr' (n:=2)
      rw [pow_succ]
      gcongr
      exact mul_le_of_le_one_left hr h₁
    have v := abs_le.mp ((he u).trans e)
    change -(C*r) ≤ l u + p u ∧ _ at v
    have v' := abs_le.mp (hp u)
    apply abs_le.mpr
    constructor <;> linarith
  have hh (u) : ‖l u ^ 2 - p u ^ 2‖ ≤ C*(C+2*|b/M|)*r^4 := by
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul]
    exact (mul_le_mul (he u) (h u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hc' : Continuous (fun u : Axis => u.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val
  have hi : Integrable (fun u => p u ^ 2) μ := by
    refine (integrable_const ((r*|b/M|)^2)).mono' ?_ (.of_forall fun u => ?_)
    · exact (((continuous_const.mul hc').mul continuous_const).pow 2).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp u) _
  have hj : Integrable (fun u => l u ^ 2 - p u ^ 2) μ :=
    (integrable_const _).mono' ((hl.pow_const 2).aestronglyMeasurable.sub
      hi.aestronglyMeasurable) (.of_forall hh)
  have hv := norm_integral_le_of_norm_le_const (μ:=μ) (.of_forall hh)
  have hg : Integrable (fun u => l u ^ 2) μ := by
    exact hj.add hi |>.congr (.of_forall fun u => show (l u ^ 2 - p u ^ 2) + p u ^ 2 = l u ^ 2 by ring)
  have eq : (∫ u, p u ^ 2 ∂μ) = (r*(b/M))^2 / 3 := by
    simp_rw [show ∀ u, p u ^ 2 = (r*(b/M))^2 * (u.val i)^2 from fun u => by unfold p;ring]
    rw [integral_const_mul,hm]
    ring
  rw [integral_sub hg hi,eq] at hv
  simpa using hv


/-- Apply the preceding spatial matrix-element expansion, with its
uniform cubic error. The density retains the residue 2M/a at each end. -/
theorem signed {C : ℝ} (ha : 0<a) (hM : 0<M) (hc : 0 ≤ C) (l : ℝ → Axis → ℝ)
    (hm : (∫ u, (u.val i)^2 ∂μ) = 1/3)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), Measurable (l r) ∧
      ∀ u : Axis, |l r u + r * u.val i * (b/M)| ≤ C*r^3) :
    (fun r => density M a μ l r - (-(b^2)/(12*π^2*a^2))*β M r ^ 3)
      =O[𝓝[>] (0:ℝ)] (fun r => β M r ^ 5) := by
  let D := C*(C+2*|b/M|)
  let K := M^2/(4*π^2*a^2)
  refine IsBigO.of_bound (K*D*(M^2+1)) ?_
  filter_upwards [self_mem_nhdsWithin,he,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr h hr'
  change 0 < r at hr
  have hw : 0 < ω M r := by unfold ω; positivity
  have hb : 0 < β M r := div_pos hr hw
  have hs : 0 < S M r := by unfold S; positivity
  have hp : 0 ≤ front M a r := by unfold front; positivity
  have h₀ : front M a r * ((r*(b/M))^2 / 3) = (b^2/(12*π^2*a^2))*β M r ^ 3 := by
    unfold front S β Z
    field_simp
    ring
  rw [bilinear,neg_div,neg_mul,neg_mul,←h₀,show ∀ x y z : ℝ,
    -(x*y) - -(x*z) = -(x*(y-z)) by intros;ring,norm_neg,norm_mul,
    Real.norm_of_nonneg hp,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ β M r ^ 5)]
  have h₁ : front M a r * (D*r^4) = K*D*(ω M r)^2 * β M r ^ 5 := by
    unfold K front S β Z
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (error μ i hc hr.le (le_of_lt hr') (l r) h.1 h.2 hm) hp).trans
  rw [h₁]
  have hd : 0 ≤ K*D := by unfold K D; positivity
  gcongr
  rw [ω,sq_sqrt (by positivity)]
  exact add_le_add_left (pow_le_one₀ hr.le (le_of_lt hr')) _

end UV.Joined
