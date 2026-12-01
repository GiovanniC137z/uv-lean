import UV.ClosedReturnFrequency
import UV.ContinueTwoBandFourier

/-! The transverse current of two consecutive, possibly winding, lifts.
Spatial projections are taken before adding the currents at their two times. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory UV.NeutralTipMaxwell UV.SectorPlane UV.RevisionSpectrum
open scoped RealInnerProductSpace

private def complexLift (z : Spatial) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => (z i:ℂ)

private theorem complexLift_norm (z : Spatial) : ‖complexLift z‖=‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,complexLift]

def chordCurrent (p x z : Spatial) (r t ν : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  ((exp (-r*‖p‖):ℂ)*Complex.exp ((ν*t:ℝ)*Complex.I)*
    twoBandDisplacementWave p x*segment ⟪p,z⟫) • complexLift (transverse p z)

private theorem current_norm (p x z : Spatial) (r t ν : ℝ) :
    ‖chordCurrent p x z r t ν‖=exp (-r*‖p‖)*‖segment ⟪p,z⟫‖*‖transverse p z‖ := by
  simp only [chordCurrent,norm_smul,norm_mul,complexLift_norm,twoBand_displacement_wave_norm,
    Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_one]

/-- Raw Euclidean spectral density; the second oriented lift starts at the
endpoint of the first. Only the constant spatial mode is removed. -/
def pairCurrentSpectrum (δ : Fin 3 → ℝ) (r u s t : ℝ) (x z w : Spatial)
    (k : OrderedHopWinding) (ν : ℝ) : ℝ :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else ‖chordCurrent p x z r s ν + chordCurrent p (x+z) w u t ν‖^2 *
    (ν^2+‖p‖^2)⁻¹

private theorem reverse_current (p x z : Spatial) (r u τ ν : ℝ) :
    chordCurrent p x z r 0 ν + chordCurrent p (x+z) (-z) u τ ν =
    (((exp (-r*‖p‖):ℂ) - (exp (-u*‖p‖):ℂ)*Complex.exp ((ν*τ:ℝ)*Complex.I))*
     twoBandDisplacementWave p x*segment ⟪p,z⟫) • complexLift (transverse p z) := by
  have w : twoBandDisplacementWave p (x+z) =
      twoBandDisplacementWave p x*Complex.exp (Complex.I*(⟪p,z⟫:ℂ)) := by
    simp only [twoBandDisplacementWave,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [real_inner_comm z p,mul_comm (Complex.I) _]
  have rev : complexLift (transverse p (-z)) = -complexLift (transverse p z) := by
    rw [show transverse p (-z) = -transverse p z from map_neg _ _]
    ext i; simp [complexLift]
  simp only [chordCurrent,rev,w,inner_neg_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    smul_neg,←neg_smul,←add_smul]
  congr 1
  linear_combination -((exp (-u*‖p‖):ℂ)*Complex.exp ((ν*τ:ℝ)*Complex.I)*twoBandDisplacementWave p x) *
    segment_reversal ⟪p,z⟫

theorem reversed_pair_spectrum (δ : Fin 3→ℝ) (r u τ : ℝ) (x z : Spatial)
    (k : OrderedHopWinding) (ν : ℝ) :
    pairCurrentSpectrum δ r u 0 τ x z (-z) k ν=returnModeSpectrum δ r u τ z k ν := by
  by_cases hk : k=0
  · simp [pairCurrentSpectrum,returnModeSpectrum,hk]
  simp only [pairCurrentSpectrum,returnModeSpectrum,returnSpectrum,if_neg hk,reverse_current,norm_smul,
    norm_mul,twoBand_displacement_wave_norm,mul_one,complexLift_norm,mul_pow]
  ring

private theorem pair_density_measurable (δ : Fin 3 → ℝ) (r u s t : ℝ) (x z w : Spatial)
    (k : OrderedHopWinding) : Measurable (pairCurrentSpectrum δ r u s t x z w k) := by
  change Measurable (fun ν => pairCurrentSpectrum δ r u s t x z w k ν)
  unfold pairCurrentSpectrum chordCurrent
  by_cases h : k=0 <;> simp only [h,if_true,if_false] <;> fun_prop

/-- Integration in frequency at a fixed momentum bounds the two-link
contraction by twice the sum of the two equal-time contractions. -/
theorem pair_frequency_bound {d : ℝ} (hd : 0<d) (r u s t : ℝ) (x z w : Spatial)
    (k : OrderedHopWinding) :
    let δ := fun _ : Fin 3 => d
    let f := pairCurrentSpectrum δ r u s t x z w k
    Integrable f ∧ 0≤(∫ ν,f ν)/(2*π) ∧
      (∫ ν,f ν)/(2*π) ≤ transverseTerm δ r z k + transverseTerm δ u w k := by
  intro δ f
  by_cases hk : k=0
  · subst k
    have zero : f=fun _ => 0 := by funext ν; simp [f,pairCurrentSpectrum]
    simp [zero,transverseTerm,weight]
  let p := orderedTorusMomentum δ k
  have hp : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) hk)
  let J := fun (v : ℝ) (y : Spatial) => exp (-v*‖p‖)*‖segment ⟪p,y⟫‖*‖transverse p y‖
  let K := 2*(J r z^2+J u w^2)
  let G := fun ν : ℝ => (ν^2+‖p‖^2)⁻¹
  have iG : Integrable G := continueCauchy_integrable hp
  have mf := pair_density_measurable δ r u s t x z w k
  have fn (ν) : 0≤f ν := by dsimp only [f,pairCurrentSpectrum,if_neg hk]; positivity
  have bd (ν) : f ν≤K*G ν := by
    have tri := norm_add_le (chordCurrent p x z r s ν) (chordCurrent p (x+z) w u t ν)
    simp only [current_norm] at tri
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    simp only [f,pairCurrentSpectrum,if_neg hk]
    apply mul_le_mul_of_nonneg_right _ (show 0≤G ν by dsimp [G]; positivity)
    change ‖chordCurrent p x z r s ν + chordCurrent p (x+z) w u t ν‖^2 ≤ K
    change _ ≤ (J r z + J u w)^2 at sq
    dsimp only [K]; nlinarith only [sq,sq_nonneg (J r z-J u w)]
  have fi := (iG.const_mul K).mono' mf.aestronglyMeasurable (ae_of_all _ fun ν =>
    (Real.norm_of_nonneg (fn ν)).le.trans (bd ν))
  refine ⟨fi,div_nonneg (integral_nonneg fn) (by positivity),?_⟩
  have cmp := integral_mono fi (iG.const_mul K) bd
  rw [integral_const_mul] at cmp
  have mass := (return_spectrum_integral hp 1 0 0).2
  have one : returnSpectrum ‖p‖ 1 0 0 = G := by funext ν; simp [returnSpectrum,G]
  rw [one] at mass
  norm_num at mass
  apply (div_le_div_of_nonneg_right cmp (by positivity : 0≤2*π)).trans_eq
  rw [mul_div_assoc,mass]
  simp only [transverseTerm,weight,if_neg hk,J,K,mul_pow,←exp_nat_mul]
  dsimp only [p]
  push_cast
  ring_nf

/-- Fixed positive depths on a cubic torus. This quadratic length bound is
uniform in both visit times and in the winding, before averaging over lifts. -/
theorem full_pair_variance_bound {d : ℝ} (hd : 0<d) :
    ∃ C>0, ∀ {b r u : ℝ}, 0<b → b≤r → b≤u → r≤1 → u≤1 →
    ∀ (s t : ℝ) (x z w : Spatial),
    let δ := fun _ : Fin 3 => d
    let V := (2*π/d)^3
    let F := fun k => (∫ ν,pairCurrentSpectrum δ r u s t x z w k ν)/(2*π)
    Summable F ∧ (∑' k,F k)/(2*V) ≤ C*b⁻¹^2*(‖z‖+‖w‖)^2 := by
  let V := (2*π/d)^3
  let D := (26/d)*(exp (2*d)/(2*d)^2)/(2*V)
  have hV : 0<V := by dsimp [V]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨2*D,by positivity,?_⟩
  intro b r u hb br bu capr capu s t x z w δ V' F
  have posr := hb.trans_le br
  have posu := hb.trans_le bu
  have sum := ((torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) posr hV z).2.1).add
    ((torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) posu hV w).2.1)
  have bound := fun k => (pair_frequency_bound hd r u s t x z w k).2
  have sm : Summable F := sum.of_nonneg_of_le (fun k => (bound k).1) (fun k => (bound k).2)
  refine ⟨sm,?_⟩
  have cmp := sm.tsum_le_tsum (fun k => (bound k).2) sum
  rw [((torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) posr hV z).2.1).tsum_add
    ((torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) posu hV w).2.1)] at cmp
  have one {v : ℝ} (bv : b≤v) (cap : v≤1) (y : Spatial) :
      variance δ V v y≤D*b⁻¹^2*‖y‖^2 := by
    apply (long_chord_bound hd (fun _ => le_rfl) hV (hb.trans_le bv) cap y).2.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hb.trans_le bv).le)
      (inv_anti₀ hb bv) 2) hD.le) (sq_nonneg _)
  have both := add_le_add (one br capr z) (one bu capu w)
  have hh := div_le_div_of_nonneg_right cmp (by positivity : 0≤2*V)
  rw [add_div] at hh
  change _ ≤ variance δ V r z+variance δ V u w at hh
  refine (hh.trans both).trans ?_
  have q : ‖z‖^2+‖w‖^2 ≤ 2*(‖z‖+‖w‖)^2 := by nlinarith [norm_nonneg z,norm_nonneg w,sq_nonneg ‖z‖,sq_nonneg ‖w‖,mul_nonneg (norm_nonneg z) (norm_nonneg w)]
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg hD.le (sq_nonneg b⁻¹))]

/-- Absolute integrability in the product of mode counting measure and
continuous frequency measure. Integrating in either order is legitimate. -/
theorem pair_spectrum_integrable {d r u : ℝ} (hd : 0<d) (hr : 0<r) (hu : 0<u)
    (s t : ℝ) (x z w : Spatial) :
    let δ := fun _ : Fin 3 => d
    let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure ℝ)
    let F := fun a : OrderedHopWinding×ℝ => pairCurrentSpectrum δ r u s t x z w a.1 a.2/(2*π)
    Integrable F μ ∧ (∫ a,F a ∂μ) =
      ∑' k,(∫ ν,pairCurrentSpectrum δ r u s t x z w k ν)/(2*π) := by
  intro δ μ F
  have one := pair_frequency_bound hd r u s t x z w
  have mf : Measurable F := measurable_from_prod_countable_right fun k =>
    (pair_density_measurable δ r u s t x z w k).div_const _
  have nn (k ν) : 0≤F (k,ν) := by
    dsimp only [F,pairCurrentSpectrum]
    split <;> positivity
  have sm (a : ℝ) (ha : 0<a) (y : Spatial) :=
    (torus_projection_identity (δ:=δ) (V:=1) hd (fun _ => le_rfl) ha (by norm_num) y).2.1
  have bound := (sm r hr z).add (sm u hu w)
  have sums := bound.of_nonneg_of_le (fun k => (one k).2.1) (fun k => (one k).2.2)
  have fiber (k) : (∫ ν, F (k,ν))=(∫ ν,pairCurrentSpectrum δ r u s t x z w k ν)/(2*π) :=
    integral_div _ _
  have ji : Integrable F μ := (integrable_prod_iff mf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun k =>
    (one k).1.div_const _,integrable_count_iff.mpr (sums.congr fun k => by
      simp only [Real.norm_of_nonneg (nn k _),fiber]
      exact (Real.norm_of_nonneg (one k).2.1).symm)⟩
  refine ⟨ji,?_⟩
  rw [integral_prod F ji,integral_countable' ji.integral_prod_left]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,fiber]

theorem integrated_reversed_current {d r u τ : ℝ} (hd : 0<d) (hr : 0<r) (hu : 0<u)
    (ht : 0≤τ) (x z : Spatial) :
    let δ := fun _ : Fin 3 => d
    let V := (2*π/d)^3
    let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure ℝ)
    (∫ a : OrderedHopWinding×ℝ,pairCurrentSpectrum δ r u 0 τ x z (-z) a.1 a.2/(2*π) ∂μ)/(2*V)
      = returnHalfVariance d r u τ z := by
  intro δ V μ
  rw [(pair_spectrum_integrable hd hr hu 0 τ x z (-z)).2]
  simp_rw [reversed_pair_spectrum]
  exact (frequency_sum_half_variance hd hr hu ht z).2

end UV.ClosedReturn
