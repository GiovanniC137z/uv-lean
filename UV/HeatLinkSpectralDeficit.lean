import UV.ContinueTwoBandFourierRankOne
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Nonlinear determinant deficit and finite-mode compression. The
weights used below are the diagonal entries of a finite orthogonal
projection in a full spectral basis. -/

noncomputable section
open Real Set Filter
open scoped ComplexInnerProductSpace ENNReal
namespace UV.HeatLinkDeterminant

def deficit (x : ℝ) := x-log (1+x)

theorem deficit_bounds {x : ℝ} (hx : 0≤x) :
    x^2/(2*(1+x)) ≤ deficit x ∧ deficit x≤x ∧ x^3/(1+x)^2 ≤ 2*deficit x := by
  let F := fun y : ℝ => deficit y-y^2/(2*(1+y))
  have hd (y : ℝ) (hy : 0≤y) : HasDerivAt F (y^2/(2*(1+y)^2)) y := by
    have hpos : 0<1+y := by linarith
    have hb := (hasDerivAt_id y).const_add 1
    have h := ((hasDerivAt_id y).sub (hb.log hpos.ne')).sub
      (((hasDerivAt_id y).pow 2).div (hb.const_mul 2) (by positivity))
    convert h using 1
    simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp; ring
  have hmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy; rw [(hd y (interior_subset hy)).deriv]; positivity
  have hbase := hmono (show (0:ℝ)∈Ici (0:ℝ) from le_refl (0:ℝ)) (show x∈Ici (0:ℝ) from hx) hx
  simp only [F,deficit,add_zero,log_one,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div] at hbase
  have h₁ : x^2/(2*(1+x)) ≤ deficit x := by unfold deficit; linarith only [hbase]
  have hx' : 0<1+x := by linarith
  refine ⟨h₁,sub_le_self _ (log_nonneg (by linarith)),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2))
  field_simp
  nlinarith [sq_nonneg x]

theorem compressed_deficit {I : Type*} (x w : I → ℝ) (hx : ∀ i, 0≤x i) (hw : ∀ i, w i∈Icc 0 1)
    (hs : Summable x) {N : ℝ} (hN : HasSum w N) :
    let a := ∑' i, w i*x i
    a^2/(2*(N+a)) ≤ ∑' i, deficit (x i) := by
  intro a
  have hdef (i) := deficit_bounds (hx i)
  have hn (i) : 0≤deficit (x i) := (div_nonneg (sq_nonneg _) (by have := hx i; positivity)).trans (hdef i).1
  have hd := hs.of_nonneg_of_le hn (fun i => (hdef i).2.1)
  have ha := hs.of_nonneg_of_le (fun i => mul_nonneg (hw i).1 (hx i))
    (fun i => mul_le_of_le_one_left (hx i) (hw i).2)
  have hap : 0≤a := tsum_nonneg (fun i => mul_nonneg (hw i).1 (hx i))
  have hNp : 0≤N := hN.tsum_eq ▸ tsum_nonneg fun i => (hw i).1
  rcases eq_or_lt_of_le (add_nonneg hNp hap) with hzero | hpos
  · rw [←hzero,mul_zero,div_zero]; exact tsum_nonneg hn
  let t := a/(N+a)
  have hpoint (i) : (2*t-t^2)*(w i*x i)-t^2*w i ≤ 2*deficit (x i) := by
    have hden : 0<1+x i := by linarith [hx i]
    have hsq : (2*t-t^2)*x i-t^2 ≤ (x i)^2/(1+x i) := by
      rw [le_div_iff₀ hden]
      nlinarith only [sq_nonneg (x i-t*(1+x i))]
    have hcomp := (div_le_iff₀ (by linarith : 0<2*(1+x i))).mp (hdef i).1
    have hl : (2*t-t^2)*x i-t^2 ≤ 2*deficit (x i) := hsq.trans (by
      rw [div_le_iff₀ hden]; linarith only [hcomp])
    calc
      _ = w i*((2*t-t^2)*x i-t^2) := by ring
      _ ≤ w i*(2*deficit (x i)) := mul_le_mul_of_nonneg_left hl (hw i).1
      _ ≤ _ := mul_le_of_le_one_left (by linarith [hn i]) (hw i).2
  have h := ((ha.mul_left (2*t-t^2)).sub (hN.summable.mul_left (t^2))).tsum_le_tsum hpoint (hd.mul_left 2)
  rw [Summable.tsum_sub (ha.mul_left _) (hN.summable.mul_left _),tsum_mul_left,tsum_mul_left,tsum_mul_left,hN.tsum_eq] at h
  change (2*t-t^2)*a-t^2*N ≤ 2*(∑' i,deficit (x i)) at h
  have he : (2*t-t^2)*a-t^2*N = a^2/(N+a) := by dsimp [t]; field_simp; ring
  rw [he,div_le_iff₀ hpos] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

/-- Parseval pays the rank exactly, including when the chosen Fourier
projection does not commute with the operator in its spectral basis. -/
theorem projected_trace_deficit {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis I ℂ H) (v : J → H) (hv : Orthonormal ℂ v) (P : Finset J)
    (x : I → ℝ) (hx : ∀ i, 0≤x i) (hs : Summable x) :
    let w := fun i => ∑ j∈P, ‖⟪e i,v j⟫‖^2
    let a := ∑' i, w i*x i
    a^2/(2*((P.card:ℝ)+a)) ≤ ∑' i, deficit (x i) := by
  intro w
  have hW (i) : w i∈Icc (0:ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
    dsimp only [w]; simp_rw [norm_inner_symm (e i)]
    simpa only [e.orthonormal.norm_eq_one,one_pow] using
      hv.sum_inner_products_le (s := P) (e i)
  have hsum (j) : HasSum (fun i => ‖⟪e i,v j⟫‖^2) 1 := by
    simpa only [ENNReal.toReal_ofNat,rpow_two,e.repr_apply_apply,LinearIsometryEquiv.norm_map,hv.norm_eq_one,one_pow] using
      lp.hasSum_norm (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) (e.repr (v j))
  apply compressed_deficit x w hx hW hs
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hasSum_sum (s := P) (fun j _ => hsum j)

end UV.HeatLinkDeterminant
