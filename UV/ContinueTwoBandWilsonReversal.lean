import UV.ContinueTwoBandFourierCellMass

/-! Reversing the oriented straight Wilson segment for a real
connection and reversing its winding in the original rectangular cell. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace UV.SectorPlane

theorem twoBand_straight_segment_reverse (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (q t : ℝ) (x z : Spatial) :
    twoBandSpatialWilson A q t (x+z) (-z) = conj (twoBandSpatialWilson A q t x z) := by
  have he (s : ℝ) : x+z+s • (-z) = x+(1-s) • z := by rw [sub_smul,one_smul,smul_neg]; abel
  have hi : (∫ s in (0:ℝ)..1, A (t,x+z+s • (-z)) (-z)) =
      -(∫ s in (0:ℝ)..1, A (t,x+s • z) z) := by
    simp_rw [he,map_neg,intervalIntegral.integral_neg]
    congr 1
    simpa only [sub_self,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (fun s : ℝ => A (t,x+s • z) z) (a:=0) (b:=1) 1)
  simp only [twoBandSpatialWilson,hi,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  ring_nf

theorem twoBand_spatial_wilson_periodic (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (q t : ℝ) (a : Spatial) (h : ∀ x, A (t,x+a) = A (t,x)) (x z : Spatial) :
    twoBandSpatialWilson A q t (x+a) z = twoBandSpatialWilson A q t x z := by
  simp only [twoBandSpatialWilson,add_right_comm x a,h]

/-- The periodic spatial hopping is Hermitian for a real connection.
Every summand is paired with its reversed displacement and opposite
lattice winding. -/
theorem twoBand_periodized_hop_hermitian (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (q g σ L₁ L₂ L₃ t : ℝ)
    (hp : ∀ (n : ℤ × ℤ × ℤ) (x : Spatial),
      A (t,x+repairTorusMomentum L₁ L₂ L₃ n) = A (t,x)) (x y : Spatial) :
    twoBandPeriodizedHop A q g σ L₁ L₂ L₃ t y x = conj (twoBandPeriodizedHop A q g σ L₁ L₂ L₃ t x y) := by
  rw [twoBandPeriodizedHop,twoBandPeriodizedHop,Complex.conj_tsum,
    ← (Equiv.neg (ℤ × ℤ × ℤ)).tsum_eq (fun n => twoBandWindingHop A q g σ L₁ L₂ L₃ t y x n)]
  apply tsum_congr
  intro n
  let a := repairTorusMomentum L₁ L₂ L₃ n
  let z := y-x+a
  have hm : repairTorusMomentum L₁ L₂ L₃ (-n) = -a := by
    ext i
    fin_cases i <;> simp [a,repairTorusMomentum]
  have hd : x-y+repairTorusMomentum L₁ L₂ L₃ (Equiv.neg _ n) = -z := by
    change x-y+repairTorusMomentum L₁ L₂ L₃ (-n) = -z
    rw [hm]; dsimp [z]; abel
  have hh : x+z = y+a := by dsimp [z]; abel
  have hw := twoBand_straight_segment_reverse A q t x z
  rw [hh,twoBand_spatial_wilson_periodic A q t a (hp n)] at hw
  simp only [twoBandWindingHop,hd,show y-x+repairTorusMomentum L₁ L₂ L₃ n=z from rfl,
    hw,twoBandDisplacementDensity,norm_neg,map_mul,Complex.conj_ofReal]

end UV.SectorPlane
