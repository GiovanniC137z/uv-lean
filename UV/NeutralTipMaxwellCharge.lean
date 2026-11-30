import UV.NeutralTipMaxwellGreen
import UV.NeutralTipChargeTaylor

/-! The neutral-tip charge asymptotic with the actual finite-width Maxwell
variance on the spatial cubic torus. -/

noncomputable section
open Real MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
open UV.SectorPlane UV.NeutralTipCharge
namespace UV.NeutralTipMaxwell

/-- Half the variance on the physical radial interval. The displacement is
the lifted heat step sqrt(r) Y, so periodic wraparound never truncates it. -/
def heatChord (d V r : ℝ) (y : HeatStepSpace) : ℝ :=
  if r∈Ioc (0:ℝ) 1 then variance (fun _ => d) V r (sqrt r • y)/2 else 0

theorem heat_chord_measurable {d V : ℝ} (hd : 0<d) (hV : 0<V) :
    Measurable (Function.uncurry (heatChord d V)) := by
  let f := fun (k : OrderedHopWinding) (p : ℝ × HeatStepSpace) =>
    if p.1∈Ioc (0:ℝ) 1 then transverseTerm (fun _ => d) p.1 ((sqrt p.1) • p.2) k else 0
  have seg : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  have m (k : OrderedHopWinding) : Measurable (f k) := by
    apply Measurable.ite (measurableSet_Ioc.preimage measurable_fst) _ measurable_const
    by_cases hk : k=0
    · simp only [transverseTerm,weight,if_pos hk,zero_mul]; exact measurable_const
    · simp only [transverseTerm,weight,if_neg hk,transverse]; fun_prop
  have e (p : ℝ × HeatStepSpace) : Summable fun k => f k p := by
    by_cases h : p.1∈Ioc (0:ℝ) 1
    · simp only [f,if_pos h]
      exact (torus_projection_identity hd (fun _ => le_rfl) h.1 hV _).2.1
    · simp only [f,if_neg h]; exact summable_zero
  have sum : Measurable (fun p => ∑' k, f k p) :=
    measurable_of_tendsto_metrizable' atTop (fun I : Finset OrderedHopWinding =>
      Finset.measurable_sum I (fun k _ => m k)) (tendsto_pi_nhds.mpr (fun p => (e p).hasSum))
  convert (sum.div_const (2*V) |>.div_const 2) using 1
  funext p; by_cases h : p.1∈Ioc (0:ℝ) 1 <;>
    simp only [Function.uncurry,heatChord,variance,f,h,↓reduceIte,tsum_zero,zero_div]

private theorem sqrt_displacement (r : ℝ) (y : HeatStepSpace) :
    ‖sqrt r • y‖=sqrt r*‖y‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

/-- The short, long and local logarithmic bounds all follow for the same
projected Maxwell covariance and the same cubic torus. -/
theorem heat_chord_bounds {d : ℝ} (hd : 0<d) :
    let L := 2*π/d
    let V := L^3
    let A := heatChord d V
    ∃ C : ℝ, 0≤C ∧ (∀ r y, 0≤A r y) ∧
      (∀ r y, 0<r → r≤1 → sqrt r*‖y‖≤L/2 → A r y≤C*((sqrt r*‖y‖)^2+(sqrt r*‖y‖)/r)) ∧
      (∀ r y, 0<r → r≤1 → L/2<sqrt r*‖y‖ → A r y≤C*(1+r⁻¹^2)*(sqrt r*‖y‖)^2) ∧
      (∀ y : HeatStepSpace, ∃ K : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
        |A r y - scalarHalfVariance r (sqrt r*‖y‖)|≤K*(1+|log r|)) := by
  intro L V A
  have hL : 0<L := by dsimp [L]; positivity
  have hV : 0<V := pow_pos hL _
  let B := ((26/d)*(exp (2*d)/(2*d)^2)/(2*V))
  have b0 : 0≤B := by dsimp [B]; positivity
  obtain ⟨K,k0,image⟩ := cubic_local_kernel hd
  obtain ⟨Q,q0,proj⟩ := projection_log_error hd (δ := fun _ => d) (fun _ => le_rfl) hV
  let C := K+(16*π)⁻¹+B
  have c0 : 0≤C := by dsimp [C]; positivity
  have kc : K≤C := by dsimp [C]; linarith [show 0≤(16*π)⁻¹ by positivity]
  have bc : B≤C := by dsimp [C]; linarith [show 0≤(16*π)⁻¹ by positivity]
  have fc : (16*π)⁻¹ ≤ C := by dsimp [C]; linarith
  have val (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) (y : HeatStepSpace) :
    A r y=variance (fun _ => d) V r (sqrt r • y)/2 := if_pos hr
  refine ⟨C,c0,?_,?_,?_,?_⟩
  · intro r y
    by_cases h : r∈Ioc (0:ℝ) 1
    · rw [val r h y]
      exact div_nonneg (long_chord_bound hd (fun _ => le_rfl) hV h.1 h.2 _).1 (by norm_num)
    · simp [A,heatChord,h]
  · intro r y hr hr' short
    rw [val r ⟨hr,hr'⟩ y]
    have bound := short_transverse_upper hd (fun _ => le_rfl) hV hr k0 (image r hr) (sqrt r • y)
      ((sqrt_displacement r y).symm ▸ short)
    rw [sqrt_displacement] at bound
    apply bound.trans
    let l := sqrt r*‖y‖
    have nn : 0≤l/r := by dsimp [l]; positivity
    change l^2*K+l/(16*π*r) ≤ C*(l^2+l/r)
    rw [show l/(16*π*r)=(l/r)*(16*π)⁻¹ by ring,mul_add,mul_comm C (l^2),mul_comm C (l/r)]
    exact add_le_add (mul_le_mul_of_nonneg_left kc (sq_nonneg _)) (mul_le_mul_of_nonneg_left fc nn)
  · intro r y hr hr' _
    rw [val r ⟨hr,hr'⟩ y]
    obtain ⟨nonneg,long⟩ := long_chord_bound hd (fun _ => le_rfl) hV hr hr' (sqrt r • y)
    rw [sqrt_displacement] at long
    apply (half_le_self nonneg).trans (long.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change B*r⁻¹^2 ≤ _
    calc _ ≤ C*r⁻¹^2 := mul_le_mul_of_nonneg_right bc (sq_nonneg _)
      _ ≤ C*(1+r⁻¹^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) c0
  · intro y
    let M := (L/2)^2*K
    have m0 : 0≤M := mul_nonneg (sq_nonneg _) k0
    refine ⟨Q/2+M,?_⟩
    have scaled : Tendsto (fun r : ℝ => sqrt r*‖y‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sqrt_zero,zero_mul] using
        ((continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const ‖y‖
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), r<1 from (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds),
      scaled.eventually_lt_const (half_pos hL)] with r hr hr' hball
    change 0<r at hr
    rw [val r ⟨hr,hr'.le⟩ y,←sqrt_displacement]
    let z := sqrt r • y
    have hz : ‖z‖≤L/2 := (sqrt_displacement r y).symm ▸ hball.le
    have sc := short_scalar_remainder hd (fun _ => le_rfl) V hr k0 (image r hr) z hz
    have cut := proj r hr hr'.le z
    let S := scalarVariance (fun _ => d) V r z
    let T := variance (fun _ => d) V r z
    change |T/2-scalarHalfVariance r ‖z‖|≤_
    calc _ ≤ |T/2-S/2|+|S/2-scalarHalfVariance r ‖z‖| := abs_sub_le ..
      _ ≤ Q*(1+|log r|)/2+M := by
        rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact add_le_add (div_le_div_of_nonneg_right cut (by norm_num))
          (sc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) k0))
      _ ≤ (Q/2+M)*(1+|log r|) := by nlinarith [mul_nonneg m0 (abs_nonneg (log r))]

/-- The first nonpolynomial electric correction for the concrete projected
torus Maxwell hop. An extra nonnegative Coulomb mark may be correlated
with the hop whenever its order-q moment exists for some q>10. -/
theorem cubic_charge_coefficient {d κ : ℝ} (hd : 0<d) (hκ : 0<κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0<r → 0≤ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B : ℝ} (hB : 0≤B)
    (bounded : ∀ r, 0<r → |ρ r|≤B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (H : ℝ × HeatStepSpace → ℝ) (hH : Measurable H) (hH0 : ∀ p, 0≤H p)
    {q : ℝ} (hq : 10<q) (hHi : Integrable (fun p => H p^q) ((quarticRadiusLaw ρ).prod (heatStepLaw κ))) :
    let V := (2*π/d)^3
    let ξ := (quarticRadiusLaw ρ).prod (heatStepLaw κ)
    let J := fun p : ℝ × HeatStepSpace => heatChord d V p.1 p.2+H p
    Tendsto (fun u : ℝ => ((∫ p, exp (-(u*J p)) ∂ξ)-chargeMomentPolynomial ξ J u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 ((ρ₀*(10395*(2*κ)^5)/(5*(16*π)^10))/(Nat.factorial 9:ℝ))) := by
  obtain ⟨C,c0,nn,short,long,logerr⟩ := heat_chord_bounds hd
  have vol : 0<(2*π/d)^3 := by positivity
  apply heat_chord_charge_coefficient hκ (c := (2*π/d)/2) (by positivity) c0 hρ hn hB bounded tip
    (heatChord d _) (heat_chord_measurable hd vol) nn _ short long logerr H hH hH0 hq hHi
  intro r h y
  exact if_neg (fun hr => h.not_ge hr.2)

/-- The instantaneous one-hop coefficient, with no extra Coulomb mark,
follows directly from the one-hop torus variance and the radial law. -/
theorem instantaneous_charge_coefficient {d κ : ℝ} (hd : 0<d) (hκ : 0<κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0<r → 0≤ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B : ℝ} (hB : 0≤B)
    (bounded : ∀ r, 0<r → |ρ r|≤B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀)) :
    let ξ := (quarticRadiusLaw ρ).prod (heatStepLaw κ)
    let J := Function.uncurry (heatChord d ((2*π/d)^3))
    Tendsto (fun u : ℝ => ((∫ p, exp (-(u*J p)) ∂ξ)-chargeMomentPolynomial ξ J u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 ((ρ₀*(10395*(2*κ)^5)/(5*(16*π)^10))/(Nat.factorial 9:ℝ))) := by
  simpa only [Function.uncurry,add_zero] using cubic_charge_coefficient hd hκ hρ hn hB bounded tip
    (fun _ => 0) measurable_const (fun _ => le_rfl) (q := 11) (by norm_num)
    (by simp)

end UV.NeutralTipMaxwell
