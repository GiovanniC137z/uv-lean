import UV.ThermalPairGraphLines

/-! The charged Matsubara coefficient has a harmonic tail at fixed
spatial winding. Absolute graph convergence uses correlations between
lines and cannot be inferred from absolute convergence of each
individual line's Fourier series. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Real UV.SectorPlane

theorem charged_frequency_not_summable {t : ℝ} (ht : 0<t)
    (d u m : ℝ) (p : OrderedHopWinding) :
    ¬ Summable (fun n : ℤ => ‖chargedLine t d u m (n,p)‖) := by
  intro h
  let E := sqrt (m^2+(radius d p)^2)
  let W := heat d u p
  let c := W/(E+t)
  have en : 0≤E := sqrt_nonneg _
  have wp : 0<W := exp_pos _
  have ec : 0<E+t := add_pos_of_nonneg_of_pos en ht
  have cp : 0<c := div_pos wp ec
  have hn : Summable (fun n : ℕ => ‖chargedLine t d u m ((n:ℤ),p)‖) :=
    h.comp_injective Nat.cast_injective
  have minor (n : ℕ) : c*(1/((n:ℝ)+1))≤‖chargedLine t d u m ((n:ℤ),p)‖ := by
    let ν := t*((n:ℝ)+1/2)
    have vp : 0<ν := by dsimp only [ν]; positivity
    have root : sqrt (ν^2+E^2)≤E+ν := by
      apply sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith only [mul_nonneg en vp.le]
    have cap : E+ν≤(E+t)*((n:ℝ)+1) := by
      dsimp only [ν]
      nlinarith only [mul_nonneg en (Nat.cast_nonneg (α:=ℝ) n),ht.le]
    have rp : 0<sqrt (ν^2+E^2) :=
      sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos vp) (sq_nonneg _))
    have e : fermionFrequency t (n:ℤ)=ν := by simp [fermionFrequency,ν]
    unfold chargedLine
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg wp.le,e,hopping_interval_norm,twoBandFrequencyBound,sq_abs]
    change c*(1/((n:ℝ)+1))≤W*(sqrt (ν^2+E^2))⁻¹
    calc
      _ = W*(((E+t)*((n:ℝ)+1))⁻¹) := by
        dsimp only [c]
        rw [mul_inv,div_eq_mul_inv,one_div,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ rp (root.trans cap)) wp.le
  have comp := hn.of_nonneg_of_le (fun n => mul_nonneg cp.le (by positivity)) minor
  have shift : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) := by
    apply (comp.mul_left c⁻¹).congr
    intro n
    rw [←mul_assoc,inv_mul_cancel₀ cp.ne',one_mul]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one] using shift

end UV.ThermalPair.Graph
