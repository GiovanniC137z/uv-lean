import UV.SwitchedFinishDisplays
/-! The logarithmic spatial singlet sum including the zero mode, and
the flight-jump feature bound for the entire range of depths. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


def massiveLine (δ:Fin 3→ℝ) (a μ:ℝ) (k:OrderedHopWinding) :=
  let p := ‖orderedTorusMomentum δ k‖
  exp (-(a*p))/((1+p)^2*sqrt (p^2+μ^2))

set_option maxHeartbeats 1100000 in
theorem singlet_line_log {δ : Fin 3→ℝ} {d μ:ℝ}
    (hd:0<d) (hδ:∀ i,d≤δ i) (hm:0<μ) :
    ∃ C>0,∀ a:ℝ,0<a → Summable (massiveLine δ a μ) ∧
      (∑' k,massiveLine δ a μ k) ≤ C*(1+|log a|) := by
  let D := 2*(d/2)+|log (2*(d/2))|+1
  have pd : 0<D := by unfold D;positivity
  refine ⟨μ⁻¹+(26/d^3)*D,by positivity,?_⟩
  intro a ha
  let b := min a 1
  have hb : 0<b := lt_min ha zero_lt_one
  let t := b*d
  let q := exp (-t)
  have ht : 0<t := by unfold t;positivity
  have hq : |q|<1 := by rw [abs_of_pos (show 0<q from exp_pos _)];exact exp_lt_one_iff.mpr (by linarith)
  let F := fun n : ℕ => q^(n+1)/((n:ℝ)+1)
  have sumF : HasSum F (-log (1-q)) := Real.hasSum_pow_div_log_of_abs_lt_one hq
  have hF (n : ℕ) : 0≤F n := by dsimp [F]; unfold q; positivity
  have hpos : 0≤ -log (1-q) := by rw [←sumF.tsum_eq]; exact tsum_nonneg hF
  let bound := fun n : ℕ => ENNReal.ofReal (q^(n+1)/(d*((n:ℝ)+1))^3)
  let g (k:OrderedHopWinding) := if k=0 then 0 else massiveLine δ a μ k
  let f := fun k => ENNReal.ofReal (g k)
  have hzero : f 0 = 0 := by simp [f,g]
  have hrad (n : ℕ) (k : OrderedHopWinding) (hk : (n:ℝ)+1 ≤ ‖orderedTorusMomentum (fun _ => 1) k‖) :
      f k ≤ bound n := by
    by_cases h : k=0
    · simp [h,hzero]
    let p := ‖orderedTorusMomentum δ k‖
    have gap : d*((n:ℝ)+1) ≤ p := (mul_le_mul_of_nonneg_left hk hd.le).trans (scaled_spacing_le hd hδ k)
    have ep : exp (-(a*p)) ≤ q^(n+1) := by
      rw [show q^(n+1)=exp (((n+1:ℕ):ℝ)*(-t)) from (exp_nat_mul (-t) (n+1)).symm]
      apply exp_le_exp.mpr
      push_cast; dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_left gap hb.le,
        mul_le_mul_of_nonneg_right (min_le_left a 1) (show 0≤p from norm_nonneg _)]
    dsimp only [f,g,bound,massiveLine]; rw [if_neg h]
    apply ENNReal.ofReal_le_ofReal
    refine div_le_div₀ (by unfold q;positivity) ep (by positivity) ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (gap.trans (le_add_of_nonneg_left zero_le_one)) _)
      (gap.trans (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg μ)))) (by positivity) (by positivity)
  have shell := ordered_torus_radial_shell_bound f hzero bound hrad
  have cost (n : ℕ) : ENNReal.ofReal (26*((n:ℝ)+1)^2)*bound n = ENNReal.ofReal ((26/d^3)*F n) := by
    dsimp only [bound]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [F]; field_simp
  have B : ∑' k, f k ≤ ENNReal.ofReal ((26/d^3)*(-log (1-q))) := by
    apply shell.trans_eq
    simp_rw [cost]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity : (0:ℝ)≤26/d^3) (hF n))
      (sumF.summable.mul_left _),tsum_mul_left,sumF.tsum_eq]
  have nn (k) : 0≤g k := by unfold g massiveLine;split <;> positivity
  obtain ⟨ig,bg⟩ := real_summable_of_envelope nn (mul_nonneg (by positivity) hpos) B
  have eq : massiveLine δ a μ = fun k=> (if k=0 then μ⁻¹ else 0)+g k := by
    funext k
    by_cases h:k=0
    · subst k
      simp [g,massiveLine,show orderedTorusMomentum δ 0=0 by ext;simp [orderedTorusMomentum],sqrt_sq hm.le]
    · simp [h,g]
  have im : HasSum (fun k:OrderedHopWinding=> if k=0 then μ⁻¹ else 0) μ⁻¹ :=
    hasSum_ite_eq _ _
  rw [eq]
  refine ⟨(im.add ig.hasSum).summable,?_⟩
  rw [(im.add ig.hasSum).tsum_eq,add_mul]
  apply add_le_add (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))
  apply bg.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have lg := log_gap_bound (show 0<d/2 by positivity) hb (min_le_right _ _)
  rw [show 2*b*(d/2)=t by unfold t;ring] at lg
  exact lg.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show |log b|≤|log a| by
    unfold b; rcases le_total a 1 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,log_one,abs_zero];exact abs_nonneg _)) pd.le)

theorem flight_variance {δ:Fin 3→ℝ} {d V:ℝ} (hd:0<d) (hδ:∀ i,d≤δ i) (hv:0<V) :
    ∃ C>0, ∀ a:ℝ,0<a → ∀ z:Spatial,
      sqrt (variance δ V (a+‖z‖) z) ≤ C*(‖z‖ + ‖z‖/(a+‖z‖)) := by
  let C := (26/d)*(exp (2*d)/(2*d)^2)/(2*V)
  have hc : 0<C := by unfold C;positivity
  refine ⟨sqrt C,by positivity,?_⟩
  intro a ha z
  let b := min (a+‖z‖) 1
  have hb : 0<b := by unfold b;positivity
  have sm : variance δ V (a+‖z‖) z ≤ variance δ V b z := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Summable.tsum_le_tsum _
      (torus_projection_identity hd hδ (show 0<a+‖z‖ by positivity) hv z).2.1
      (torus_projection_identity hd hδ hb hv z).2.1
    intro k
    dsimp only [transverseTerm,weight]
    split
    · exact le_rfl
    · have le : b≤a+‖z‖ := min_le_left _ _
      gcongr
  have e := sm.trans (long_chord_bound hd hδ hv hb (min_le_right _ _) z).2
  apply (sqrt_le_sqrt e).trans
  change sqrt (C*b⁻¹^2*‖z‖^2) ≤ _
  rw [sqrt_mul (by positivity),sqrt_mul hc.le,sqrt_sq (by positivity),
    sqrt_sq (norm_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  unfold b
  rcases le_total (a+‖z‖) 1 with h|h
  · rw [min_eq_left h,←div_eq_inv_mul];exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [min_eq_right h,inv_one,one_mul];exact le_add_of_nonneg_right (by positivity)

end UV.ClosedReturn
