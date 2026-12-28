import UV.PairDiracRepairParseval

/-! Match composition in real carrier frequency with sewing the actual slab kernels over the physical time interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable (T : ℝ) (A B : Edge)

def combine := SlabKernel.sew (spanTime T) A B

theorem time_swap {f : ℝ → ℝ → ℂ}
    (hm : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (C : ℝ) (hb : ∀ x y,‖f x y‖ ≤ C) :
    (∫ x,∫ y,f x y ∂spanTime T ∂spanTime T) =
    ∫ y,∫ x,f x y ∂spanTime T ∂spanTime T :=
  integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun z => hb z.1 z.2))

theorem head_combine (u y : ℝ) :
    headWave T (combine T A B) u y =
      ∫ z,headWave T A u z * B.val z y ∂spanTime T := by
  have h := time_swap T
    (f := fun x z => A.val x z * B.val z y * openingFourierWave u x)
    ((A.measurable.mul
      (B.measurable.comp (measurable_snd.prodMk measurable_const))).mul
      ((opening_fourier_wave_continuous u).measurable.comp measurable_fst))
    (A.bound*B.bound) (fun x z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (A.bounded _ _) (B.bounded _ _) (norm_nonneg _) A.nonneg)
  simp only [headWave,combine,sew,←integral_mul_const]
  rw [h]
  simp only [mul_right_comm (A.val _ _) (B.val _ _)]

theorem sew_port (ht : 0≤T) (u v : ℝ) :
    port T (combine T A B) u v =
      ∫ z,headWave T A u z * tailWave T B v z ∂spanTime T := by
  have h := time_swap T
    (f := fun y z => headWave T A u z * B.val z y * openingFourierWave (-v) y)
    ((((head_meas T A).comp (measurable_const.prodMk measurable_snd)).mul
      (B.measurable.comp measurable_swap)).mul
      ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst))
    (A.bound*T*B.bound) (fun y z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (head_bound ht A _ _) (B.bounded _ _) (norm_nonneg _) (mul_nonneg A.nonneg ht))
  simp only [port,head_combine,tailWave,←integral_mul_const,←integral_const_mul]
  rw [h]
  simp only [mul_assoc]

theorem port_seam (ht : 0<T) (u v : ℝ) :
    (∫ w, port T A u w * port T B w v) = ((2*π:ℝ):ℂ)*port T (combine T A B) u v := by
  rw [sew_port T A B ht.le]
  have he (w) : port T B w v=angular T (tailWave T B v) w := port_swap ..
  simp_rw [he]
  exact (wave_product ht (headWave T A u) (tailWave T B v)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id))
    ((tail_meas T B).comp (measurable_const.prodMk measurable_id))
    _ _ (head_bound ht.le A u) (tail_bound ht.le B v)).2

end UV.FixedShell
