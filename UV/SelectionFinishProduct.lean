import UV.SelectionFinishGenerator
import UV.CompletionRootMagneticHeatGenerator

/-! Charged post-mark propagation. The split steps are contractions
even for the unbounded angular potential. On its positive ground state
the strong product limit is the exact charged eigenvalue exponential. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge
open UV.RootMagneticHeatGenerator UV.RootMagneticHeatSemigroup
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private heat_norm from UV.NeutralFinishProduct
open private apply_real_smul from UV.NeutralTipGridClock
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat
private theorem free_contraction {t : ℝ} (ht : 0<t) : ‖P t‖ ≤ 1 :=
  heat_norm ht ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive)

variable (V : ℝ→ℝ) (mV : Measurable V) (pV : ∀ r,0≤V r)

def selectionMultiplier (t : ℝ) : RadialL2→L[ℂ]RadialL2 :=
  spectralHeat radialMeasure V mV pV (positiveTime t)

theorem selection_multiplier_coe {t : ℝ} (ht : 0<t) (x : RadialL2) :
    ∀ᵐ r ∂radialMeasure,selectionMultiplier V mV pV t x r=(exp (-t*V r):ℂ)*x r := by
  simpa only [selectionMultiplier,positiveTime,max_eq_left ht.le] using
    spectralHeat_ae radialMeasure V mV pV (positiveTime t) x

private theorem step_norm {t : ℝ} (ht : 0<t) : ‖P t*selectionMultiplier V mV pV t‖≤1 := by
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (free_contraction ht)).trans ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact spectralHeat_contraction radialMeasure V mV pV (positiveTime t) v

private theorem multiplier_limit (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (x z : RadialL2) (E : ℝ) (eq : ∀ᵐ r ∂radialMeasure,z r=((E-V r:ℝ):ℂ)*x r) :
    Tendsto (fun n => (h n)⁻¹ • (selectionMultiplier V mV pV (h n) x-x)) atTop
      (𝓝 (z-E • x)) := by
  let M := UV.sourceL2Multiplier radialMeasure (fun r => (V r:ℂ))
  have rep : (↑(E • x-z) : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (V r:ℂ)*x r := by
    filter_upwards [Lp.coeFn_sub (E • x) z,Lp.coeFn_smul E x,eq] with r h1 h2 h3
    rw [h1,Pi.sub_apply,h2,Pi.smul_apply,Complex.real_smul,h3,Complex.ofReal_sub]
    ring
  have mem : x ∈ M.domain := (Lp.memLp (E • x-z)).ae_eq rep
  let y : M.domain := ⟨x,mem⟩
  have idy : M y = E • x-z := Lp.ext ((UV.sourceL2Multiplier_coe _ _ y).trans rep.symm)
  have lim := (spectralHeat_generator radialMeasure V mV pV y).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz,.of_forall hp⟩)
  change Tendsto (fun n => (h n:ℂ)⁻¹ • (selectionMultiplier V mV pV (h n) x-x)) atTop (𝓝 (-M y)) at lim
  rw [idy,neg_sub] at lim
  apply lim.congr
  intro n
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact congrArg (fun c : ℂ => c • (selectionMultiplier V mV pV (h n) x-x)) (Complex.ofReal_inv _).symm

private theorem step_limit (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (f : RealRadialL2) (E : ℝ) (eq : ∀ᵐ r ∂radialMeasure,radialComplexLift f r=
        ((E-V r:ℝ):ℂ)*G (radialComplexLift f) r) :
    let x := G (radialComplexLift f)
    Tendsto (fun n => (h n)⁻¹ •
      ((P (h n)*selectionMultiplier V mV pV (h n)) x-exp (-h n*E) • x)) atTop (𝓝 0) := by
  intro x
  let z := radialComplexLift f
  let d (n : ℕ) := (h n)⁻¹ • (selectionMultiplier V mV pV (h n) x-x)
  let y := z-E • x
  have dl : Tendsto d atTop (𝓝 y) := multiplier_limit V mV pV h hp hz x z E eq
  obtain ⟨gl,pl⟩ := selection_generator_limit h hp hz f E
  have hc : Tendsto (fun n => P (h n) (d n-y)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp dl)
    intro n
    exact ((P (h n)).le_of_opNorm_le (free_contraction (hp n)) _).trans (one_mul _).le
  have hd : HasDerivAt (fun t : ℝ => exp (-t*E)) (-E) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).neg.mul_const E).exp) using 1
    simp
  have hs : Tendsto (fun n => (h n)⁻¹ * (exp (-h n*E)-1)) atTop (𝓝 (-E)) := by
    simpa only [zero_add,neg_zero,zero_mul,exp_zero,smul_eq_mul,Function.comp_def] using
      hd.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,.of_forall hp⟩)
  have lim := ((hc.add pl).sub gl).sub (hs.smul (tendsto_const_nhds (x:=x)))
  change Tendsto _ _ (𝓝 (0+y-z-(-E) • x)) at lim
  rw [show 0+y-z-(-E) • x=0 by unfold y;rw [neg_smul]; abel] at lim
  apply lim.congr
  intro n
  change P (h n) (d n-y)+P (h n) y-(h n)⁻¹ • (x-P (h n) x)-
    ((h n)⁻¹ * (exp (-h n*E)-1)) • x=_
  rw [map_sub,sub_add_cancel,ContinuousLinearMap.mul_apply]
  unfold d
  rw [apply_real_smul,map_sub,mul_smul,sub_smul,one_smul,smul_sub,smul_sub,smul_sub,smul_sub]
  abel

private theorem telescope (A : Op) (ha : ‖A‖≤1) (x : RadialL2) {c : ℝ} (hc : 0≤c) (hb : c≤1) (k : ℕ) :
    ‖(A^k) x-c^k • x‖ ≤ k*‖A x-c • x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A,ContinuousLinearMap.mul_apply,pow_succ c,mul_smul,
      show A ((A^k) x)-c^k • c • x=A ((A^k) x-c^k • x)+c^k • (A x-c • x) by
        rw [map_sub,apply_real_smul,smul_sub];abel,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le ..).trans
    apply add_le_add (((A.le_of_opNorm_le ha _).trans (one_mul _).le).trans ih)
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hc _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc hb)

/-- Exact propagation of a charged mode under the split angular and
neutral radial heat steps, including nonintegral slab durations. -/
theorem selection_product_limit (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (k : ℕ→ℕ) {t : ℝ} (dur : Tendsto (fun n => (k n:ℝ)*h n) atTop (𝓝 t))
    (f : RealRadialL2) {E : ℝ} (he : 0≤E) (eq : ∀ᵐ r ∂radialMeasure,radialComplexLift f r=
        ((E-V r:ℝ):ℂ)*complexNeutralGreen (radialComplexLift f) r) :
    let x := complexNeutralGreen (radialComplexLift f)
    Tendsto (fun n => ((neutralFriedrichsHeat (h n)*selectionMultiplier V mV pV (h n))^(k n)) x)
      atTop (𝓝 (exp (-t*E) • x)) := by
  intro x
  let A (n : ℕ) := P (h n)*selectionMultiplier V mV pV (h n)
  let c (n : ℕ) := exp (-h n*E)
  have lim : Tendsto (fun n => (h n)⁻¹ • (A n x-c n • x)) atTop (𝓝 0) :=
    step_limit V mV pV h hp hz f E eq
  have ls : Tendsto (fun n => c n^(k n) • x) atTop (𝓝 (exp (-t*E) • x)) := by
    apply ((Real.continuous_exp.continuousAt.tendsto.comp (dur.neg.mul_const E)).smul (tendsto_const_nhds (x:=x))).congr
    intro n
    unfold c
    rw [←Real.exp_nat_mul]
    simp only [Function.comp_apply]
    congr 2
    ring
  have err : Tendsto (fun n => (A n^(k n)) x-c n^(k n) • x) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have bd := dur.mul lim.norm
    rw [norm_zero,mul_zero] at bd
    apply squeeze_zero (fun _ => norm_nonneg _) _ bd
    intro n
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,←mul_assoc,mul_inv_cancel_right₀ (hp n).ne']
    exact telescope _ (step_norm V mV pV (hp n)) x (exp_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp n).le) he)) (k n)
  simpa only [zero_add,sub_add_cancel] using err.add ls

end UV.OpticalPairVolume
