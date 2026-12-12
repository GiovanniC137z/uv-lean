import UV.RadFinishHeat
import Mathlib.Analysis.PSeries

/-! The reciprocal lattice tail used in the heat form, including the origin
and any finite spin multiplicity. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped ENNReal
namespace UV.RadFinish
open SectorPlane

theorem torus_sum {d : ℝ} (hd : 0 < d) :
    Summable (fun k => tail (orderedTorusMomentum (fun _ => d) k)) := by
  let K := orderedTorusMomentum (fun _ => d)
  let f (k : OrderedHopWinding) := if k = 0 then 0 else ENNReal.ofReal (tail (K k))
  let b (n : ℕ) := 1 / (d*((n:ℝ)+1))^4
  have h := ordered_torus_radial_shell_bound f (by simp [f])
    (fun n => ENNReal.ofReal (b n)) (by
      intro n k hk
      have he : K k = d • orderedTorusMomentum (fun _ => 1) k := by
        ext i
        change d*(k i:ℝ) = d*(1*(k i:ℝ))
        ring
      unfold f
      split
      · exact zero_le _
      apply ENNReal.ofReal_le_ofReal
      unfold tail b
      rw [he,norm_smul,Real.norm_of_nonneg hd.le]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hk hd.le).trans
        (le_add_of_nonneg_left zero_le_one)) 4)
  have hs : Summable (fun n : ℕ => (26/d^4)*(1/((n:ℝ)+1)^2)) := by
    simpa only [Nat.cast_add_one] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))).mul_left (26/d^4)
  have ht : (∑' k, f k) < ⊤ := by
    apply h.trans_lt
    have he (n : ℕ) : ENNReal.ofReal (26*((n:ℝ)+1)^2)*ENNReal.ofReal (b n) =
        ENNReal.ofReal ((26/d^4)*(1/((n:ℝ)+1)^2)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold b
      field_simp
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have hz : Summable (fun k : OrderedHopWinding => if k=0 then tail (K 0) else 0) :=
    (hasSum_ite_eq (0:OrderedHopWinding) (tail (K 0))).summable
  apply ((ENNReal.summable_toReal ht.ne).add hz).congr
  intro i
  by_cases hi : i = 0
  · simp [hi,f,K]
  · simp [hi,f,K,ENNReal.toReal_ofReal (tail_pos _).le]

def torus (s : ℕ) {d : ℝ} (hd : 0 < d) : Slots (OrderedHopWinding × Fin s) where
  k i := orderedTorusMomentum (fun _ => d) i.1
  summable := by
    simpa only [mul_one] using (torus_sum hd).mul_of_nonneg
      (Summable.of_finite (f:=fun _ : Fin s => (1:ℝ)))
      (fun _ => (tail_pos _).le) (fun _ => zero_le_one)

end UV.RadFinish
