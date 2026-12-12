import UV.ChordFinishMatch
import UV.ChordPositive

/-! Full smoothness of the ordinary relative determinant in the real
charge. The unmarked exponential remains of order σ⁻⁴, whereas every
differentiated source contributes only powers of the sample bounds. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {m : ℝ}

open scoped ComplexInnerProductSpace
variable (hd : ChordFrame) (hm : 0<m)

open private norm_sq_tsum from UV.WilsonChargeHSOperator

theorem positive (hm : 0<m) (b : Background) (hp : LatticePeriodic (hd.basis) b.A) (e : ℝ)
    :
    0 < (chordDet hd b.hs e m b.ha.continuous).re ∧
      (chordDet hd b.hs e m b.ha.continuous).im=0 :=
  relative_chord_ordinary_positive hd hm b.hs e b.ha.continuous hp
    (source_trace hd b hm e).summable (chordDet_limit hd hm b.hs b.ha hp e)

theorem square_bound (hm : 0<m) :
    ∃ H : ℝ, 0≤H ∧ ∀ (b : Background) (e : ℝ), ‖(source hd m b e).2‖^2 ≤ H/b.σ^4 := by
  obtain ⟨H,hH,hs⟩ := relative_chord_section_square hd hm
  refine ⟨H,hH,fun b e => ?_⟩
  let X := matrixEntry (source hd m b e).2
  have h (s : Finset TorusMode) : squareSum (spinCut X s) ≤ H/b.σ^4 := by
    have cut := hs _ b.hs e b.ha.continuous s (fun _ => 1) (by simp)
    apply le_trans _ cut
    apply le_of_eq
    simp only [X,squareSum,spinCut,source_matrix hd b hm,relativeSpinMatrix,relativeCompression,one_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact Finset.sum_comm
  rw [←norm_sq_tsum]
  exact (spin_square_of_cutoff X _ h).2

theorem source_margin (hm : 0<m) :
    ∃ D : ℝ, 0≤D ∧ ∀ b e, (‖(source hd m b e).1‖+1)+(‖(source hd m b e).2‖+1)^2/2≤D/b.σ^4 := by
  obtain ⟨H,hH,h⟩ := square_bound hd hm
  obtain ⟨T,hT,t⟩ := relative_chord_trace_sum hd hm
  refine ⟨T+H+2,by positivity,fun b e => ?_⟩
  have ht := t _ b.hs e b.ha.continuous (source_trace hd b hm e).summable
  rw [(source_trace hd b hm e).tsum_eq] at ht
  have hw : 2 ≤ 2/b.σ^4 := (le_div_iff₀ (pow_pos b.hs.1 _)).mpr
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ b.hs.1.le b.hs.2))
  rw [add_div,add_div]
  nlinarith [h b e,sq_nonneg (‖(source hd m b e).2‖-1)]

theorem scale_bound (hm : 0<m) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 1≤S →
      markScale (fun k => 2*weight hd m k*S^(k+15)) n ^ n ≤ C * S^((n+15)*n) := by
  let B := 1+∑ k ∈ Finset.range n, 2*weight hd m (k+1)
  have hw k := weight_pos hm k hd
  have hp : 0≤B := add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (hw _))
  refine ⟨B^n,by positivity,fun S hS => ?_⟩
  have h0 : 0≤S := zero_le_one.trans hS
  rw [pow_mul,←mul_pow]
  apply pow_le_pow_left₀
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (by norm_num) (hw _)) (pow_nonneg h0 _))
  unfold B markScale
  rw [add_mul,one_mul,Finset.sum_mul]
  apply add_le_add (one_le_pow₀ hS)
  apply Finset.sum_le_sum; intro k hk
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hS (Nat.add_le_add_right (Finset.mem_range.mp hk) 15))
    (mul_nonneg (by norm_num) (hw _))

theorem background_response (hd : ChordFrame) (hm : 0<m) (K : ℝ) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∃ p : ℕ, ∀ (b : Background), LatticePeriodic (hd.basis) b.A →
      let f := fun e => chordDet hd b.hs e m b.ha.continuous
      ContDiff ℝ ∞ f ∧ ∀ e : ℝ, ‖e‖ ≤ K → ‖iteratedDeriv n f e‖ ≤ C*scale b K^p*exp (D/b.σ^4) := by
  obtain ⟨D,hD,margin⟩ := source_margin hd hm
  obtain ⟨C,hC,hc⟩ := scale_bound hd hm n
  refine ⟨(n.factorial:ℝ)*C,D,by positivity,hD,(n+15)*n,fun b _ => ?_⟩
  have reg := source_smooth hd b hm
  dsimp only
  rw [show (fun e => chordDet hd b.hs e m b.ha.continuous) = restoredHS ∘ source hd m b from
    funext (source_value hd b hm)]
  refine ⟨(smooth_restored_weight reg).1,fun e he => ?_⟩
  let W := fun k => 2*weight hd m k*scale b K^(k+15)
  have jet : ∀ k, ‖iteratedDeriv k (source hd m b) e‖ ≤ W k := fun k => source_cost hd b hm k K e he
  have est := split_charge_cauchy_bound reg e n jet le_rfl le_rfl
  have wp : 0 ≤ markScale W n := add_nonneg zero_le_one
    (Finset.sum_nonneg fun k _ => (norm_nonneg _).trans (jet (k+1)))
  exact est.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (margin b e)) (by positivity))
    (hc _ (scale_one b K)) (pow_nonneg wp _) (by positivity)).trans_eq (by ring))

end UV.RelativeSoft.Chord
