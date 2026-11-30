import UV.ThermalPairContactTrace
import UV.ThermalPairLehmannMode
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The nonstatic Fourier coefficient of the Euclidean, time-ordered Gibbs
two-point trace. The heat weights at both endpoints of the thermal interval
dominate every interior time and justify the uncut energy sums. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal ComplexInnerProductSpace

variable {ι : Type*}

def heatPair (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) (z : ι × ι) (t : ℝ) :=
  exp (-(β-t)*E z.1-t*E z.2)/Z * ‖A z.1 z.2‖^2

def heatTwoPoint (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) (t : ℝ) :=
  ∑' z : ι × ι, heatPair β Z E A z t

/-- Both Gibbs endpoints give a common interval majorant for the trace.
This works for unbounded observables with finite Gibbs squared norm. -/
theorem heat_trace_fourier_sum [Countable ι] {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (E : ι → ℝ) (A : ι → ι → ℂ) (hA : ∀ i j, ‖A j i‖=‖A i j‖)
    (hs : Summable fun z : ι × ι => exp (-β*E z.1)/Z*‖A z.1 z.2‖^2)
    (q : ℝ → ℝ) (hq : Continuous q) (hb : ∀ t, |q t|≤1) :
    ContinuousOn (fun t => heatTwoPoint β Z E A t*q t) (Icc 0 β) ∧
    HasSum (fun z => ∫ t in (0:ℝ)..β, heatPair β Z E A z t*q t)
      (∫ t in (0:ℝ)..β, heatTwoPoint β Z E A t*q t) := by
  let W := fun z : ι × ι => exp (-β*E z.1)/Z*‖A z.1 z.2‖^2
  let M := fun z => W z + W z.swap
  have sm : Summable M := hs.add hs.prod_symm
  have cap (z) (t : ℝ) (ht : t∈Icc 0 β) : |heatPair β Z E A z t*q t| ≤ M z := by
    have ex : exp (-(β-t)*E z.1-t*E z.2) ≤ exp (-β*E z.1)+exp (-β*E z.2) := by
      rcases le_total (E z.1) (E z.2) with h|h
      · apply le_trans (b := exp (-β*E z.1)) (exp_le_exp.mpr (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]))
        exact le_add_of_nonneg_right (exp_pos _).le
      · apply le_trans (b := exp (-β*E z.2)) (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]))
        exact le_add_of_nonneg_left (exp_pos _).le
    have nn : 0≤heatPair β Z E A z t := mul_nonneg (div_pos (exp_pos _) hZ).le (sq_nonneg _)
    rw [abs_mul,abs_of_nonneg nn]
    apply (mul_le_of_le_one_right nn (hb t)).trans
    dsimp [M,W,heatPair]; rw [hA z.1 z.2,←add_mul,←add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ex hZ.le) (sq_nonneg _)
  have cont (z : ι × ι) : Continuous (fun t => heatPair β Z E A z t*q t) :=
    (show Continuous (heatPair β Z E A z) by unfold heatPair; fun_prop).mul hq
  constructor
  · simpa only [heatTwoPoint,tsum_mul_right] using continuousOn_tsum (fun z => (cont z).continuousOn) sm
      (fun z t ht => (Real.norm_eq_abs _).symm ▸ cap z t ht)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun z _ => M z)
  · intro z
    exact (cont z).aestronglyMeasurable
  · intro z; apply ae_of_all; intro t ht
    rw [uIoc_of_le hβ.le] at ht
    exact (Real.norm_eq_abs _).symm ▸ cap z t ⟨ht.1.le,ht.2⟩
  · exact ae_of_all _ fun _ _ => sm
  · exact intervalIntegrable_const
  · apply ae_of_all; intro t ht
    rw [uIoc_of_le hβ.le] at ht
    have ss : Summable (fun z => heatPair β Z E A z t*q t) := Summable.of_norm
      (sm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => (Real.norm_eq_abs _).symm ▸ cap z t ⟨ht.1.le,ht.2⟩))
    simpa only [heatTwoPoint,tsum_mul_right] using ss.hasSum

/-- Evaluation of the positive Stieltjes transform on the full transition
measure from its summable contributions, allowing coincident atoms. -/
theorem gibbs_resolvent_series {β Z x : ℝ} (hβ : 0<β) (hZ : 0<Z) (hx : 0<x)
    (E : ι → ℝ) (A : ι → ι → ℂ)
    (sum : Summable fun z : Upward E => gibbsFactor β Z z*‖A z.val.1 z.val.2‖^2/(x+gap z^2)) :
    Integrable (fun s => (x+s)⁻¹) (gibbsSpectrum β Z E A) ∧
      (∫ s, (x+s)⁻¹ ∂gibbsSpectrum β Z E A) =
        ∑' z : Upward E, gibbsFactor β Z z*‖A z.val.1 z.val.2‖^2/(x+gap z^2) := by
  let ρ := gibbsSpectrum β Z E A
  let f := fun s : ℝ => (x+s)⁻¹
  let w := fun z : Upward E => gibbsFactor β Z z*‖A z.val.1 z.val.2‖^2/(x+gap z^2)
  have wn (z : Upward E) : 0≤w z := div_nonneg
    (mul_nonneg (gibbs_factor_pos hβ hZ z).le (sq_nonneg _)) (add_nonneg hx.le (sq_nonneg _))
  have nn : 0 ≤ᵐ[ρ] f := (gibbs_positive_energy β Z E A).mono fun s h => (inv_nonneg.mpr (add_nonneg hx.le h.le))
  have exactSum : (∫⁻ s, ENNReal.ofReal (f s) ∂ρ) = ENNReal.ofReal (∑' z,w z) := by
    rw [ENNReal.ofReal_tsum_of_nonneg wn sum]
    simp only [ρ,gibbsSpectrum,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
    apply tsum_congr; intro z
    rw [←ENNReal.ofReal_mul (mul_nonneg (gibbs_factor_pos hβ hZ z).le (sq_nonneg _))]
    simp only [w,f,div_eq_mul_inv]
  have hi : Integrable f ρ := ⟨(measurable_const.add measurable_id).inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal nn).2 (exactSum.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae nn) (tsum_nonneg wn)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi nn).trans exactSum)⟩

/-- Parseval turns the finite thermal squared norm of an observable into
the joint summability used by the time-ordered trace. -/
theorem heat_pair_summable {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (embed : D →ₗᵢ[ℂ] K)
    (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (X : D →ₗ[ℂ] D) (sym : X.IsSymmetric) {β Z : ℝ} (hZ : 0<Z) (E : ι → ℝ)
    (hs : Summable (fun i => exp (-β*E i)/Z*‖X (u i)‖^2)) :
    Summable fun p : ι × ι => exp (-β*E p.1)/Z*‖⟪u p.1,X (u p.2)⟫‖^2 := by
  have row (i) : HasSum (fun j => exp (-β*E i)/Z*‖⟪u i,X (u j)⟫‖^2)
      (exp (-β*E i)/Z*‖X (u i)‖^2) := by
    apply ((core_parseval_squares embed b u basis (X (u i))).mul_left _).congr_fun
    intro j; rw [←sym (u i),norm_inner_symm]
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (div_pos (exp_pos _) hZ).le (sq_nonneg _))).mpr
  refine ⟨fun i => (row i).summable,?_⟩
  simpa only [(row _).tsum_eq] using hs

private theorem heat_pair_integral (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) (q : ℝ → ℝ) (p : ι × ι) :
    (∫ t in (0:ℝ)..β, heatPair β Z E A p t*q t) =
    ‖A p.1 p.2‖^2 * ∫ t in (0:ℝ)..β, exp (-(β-t)*E p.1-t*E p.2)/Z*q t := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro t _
  dsimp [heatPair]; ring

/-- The cosine and sine Fourier coefficients of the full time-ordered Gibbs
trace are the Lehmann resolvent and zero at each nonzero periodic frequency.
Both orientations, equal-energy states and coincident spectral atoms are
included before taking the infinite sums. -/
theorem gibbs_two_point_fourier [Countable ι] {β Z ν : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (hν : ν ≠ 0) (hc : cos (ν*β)=1) (hs : sin (ν*β)=0)
    (E : ι → ℝ) (A : ι → ι → ℂ) (sym : ∀ i j, ‖A j i‖ = ‖A i j‖)
    (sums : Summable fun z : ι × ι => exp (-β*E z.1)/Z*‖A z.1 z.2‖^2) :
    Integrable (fun s => (ν^2+s)⁻¹) (gibbsSpectrum β Z E A) ∧
    (∫ t in (0:ℝ)..β, heatTwoPoint β Z E A t*cos (ν*t)) =
      (∫ s, (ν^2+s)⁻¹ ∂gibbsSpectrum β Z E A) ∧
    (∫ t in (0:ℝ)..β, heatTwoPoint β Z E A t*sin (ν*t)) = 0 := by
  let C := fun p : ι × ι => ∫ t in (0:ℝ)..β, heatPair β Z E A p t*cos (ν*t)
  let S := fun p : ι × ι => ∫ t in (0:ℝ)..β, heatPair β Z E A p t*sin (ν*t)
  let U : Set (ι × ι) := {p | E p.1<E p.2}
  let W := fun z : Upward E => gibbsFactor β Z z*‖A z.val.1 z.val.2‖^2/(ν^2+gap z^2)
  have cosSum := heat_trace_fourier_sum hβ hZ E A sym sums (fun t => cos (ν*t)) (by fun_prop)
    (fun t => abs_cos_le_one _)
  have sinSum := heat_trace_fourier_sum hβ hZ E A sym sums (fun t => sin (ν*t)) (by fun_prop)
    (fun t => abs_sin_le_one _)
  have cosS : Summable C := cosSum.2.summable
  have sinS : Summable S := sinSum.2.summable
  have paired (z : Upward E) : C z.val + C z.val.swap = W z ∧ S z.val+S z.val.swap=0 := by
    obtain ⟨a,b⟩ := ordered_trace_pair (E z.val.1) (E z.val.2) Z (‖A z.val.1 z.val.2‖^2) hν hc hs
    simpa only [C,S,heat_pair_integral,Prod.fst_swap,Prod.snd_swap,sym z.val.1 z.val.2,
      ←mul_add,W,gibbsFactor,gap] using And.intro a b
  have sw : Summable W := ((cosS.subtype U).add (cosS.prod_symm.subtype U)).congr (fun z => (paired z).1)
  obtain ⟨hi,eq⟩ := gibbs_resolvent_series hβ hZ (sq_pos_of_ne_zero hν) E A sw
  refine ⟨hi,cosSum.2.tsum_eq.symm.trans ((upward_trace E C cosS ?_).trans
    ((tsum_congr (fun z => (paired z).1)).trans eq.symm)),sinSum.2.tsum_eq.symm.trans
    ((upward_trace E S sinS ?_).trans ?_)⟩
  · intro i j e
    dsimp only [C]
    rw [heat_pair_integral,ordered_cosine_mode (E i) (E j) Z hν hc hs,e]; simp
  · intro i j e
    dsimp only [S]
    rw [heat_pair_integral,ordered_sine_mode (E i) (E j) Z hν hc hs,e]; simp
  · simp only [(paired _).2,tsum_zero]

/-- Connected time-ordered correlators at a positive Matsubara index. Any
constant disconnected expectation cancels from both Fourier components. -/
theorem connected_lehmann_transform [Countable ι] {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (E : ι → ℝ) (A : ι → ι → ℂ) (sym : ∀ i j, ‖A j i‖=‖A i j‖)
    (sums : Summable fun z : ι × ι => exp (-β*E z.1)/Z*‖A z.1 z.2‖^2)
    (disconnected : ℝ) (n : ℕ) :
    let ν := (2*π/β)*((n:ℝ)+1)
    let C := fun t => heatTwoPoint β Z E A t - disconnected
    (∫ t in (0:ℝ)..β, C t*cos (ν*t)) = ∫ s, (ν^2+s)⁻¹ ∂gibbsSpectrum β Z E A ∧
      (∫ t in (0:ℝ)..β, C t*sin (ν*t))=0 := by
  intro ν C
  obtain ⟨hv,hc,hs⟩ := positive_matsubara_endpoints hβ n
  have four := gibbs_two_point_fourier hβ hZ hv.ne' hc hs E A sym sums
  have consts := constant_ordered_mode disconnected hv.ne' hc hs
  have sub (q : ℝ → ℝ) (hq : Continuous q) (hb : ∀ t, |q t|≤1) :
      (∫ t in (0:ℝ)..β, C t*q t) =
      (∫ t in (0:ℝ)..β, heatTwoPoint β Z E A t*q t)-(∫ t in (0:ℝ)..β, disconnected*q t) := by
    simp only [C,sub_mul]
    exact intervalIntegral.integral_sub
      ((heat_trace_fourier_sum hβ hZ E A sym sums q hq hb).1.intervalIntegrable_of_Icc hβ.le)
      ((continuous_const.mul hq).intervalIntegrable 0 β)
  constructor
  · rw [sub (fun t => cos (ν*t)) (by fun_prop) (fun t => abs_cos_le_one _),consts.1,sub_zero]; exact four.2.1
  · rw [sub (fun t => sin (ν*t)) (by fun_prop) (fun t => abs_sin_le_one _),consts.2,sub_zero]; exact four.2.2

end UV.ThermalPair
