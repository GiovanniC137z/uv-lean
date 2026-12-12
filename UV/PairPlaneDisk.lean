import UV.ContinueFiveBallSharp
import UV.ShellHeatFree

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev R (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev I (d : ℕ) := Fin 2 ⊕ Fin (d+1)
abbrev Y (d : ℕ) := EuclideanSpace ℝ (I d)
abbrev law (d : ℕ) := wilsonBallMeasure (I d)

def cut (d : ℕ) : Y d ≃ᵐ P × R d :=
  ((EuclideanSpace.measurableEquiv (I d)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : I d => ℝ))).trans
    ((EuclideanSpace.measurableEquiv (Fin 2)).symm.prodCongr
      (EuclideanSpace.measurableEquiv (Fin (d+1))).symm)

theorem cut_volume (d : ℕ) : MeasurePreserving (cut d) volume (volume.prod volume) :=
  ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm _ |>.prod
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))).symm _)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : I d => ℝ)).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (I d)))

def proj (y : Y d) := (cut d y).1

theorem proj_cont (d : ℕ) : Continuous (proj (d:=d)) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : I d => ℝ) (Sum.inl i))

theorem cut_norm (y : Y d) : ‖y‖^2 = ‖proj y‖^2+‖(cut d y).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  rfl

def rad (y : P) := √(1-‖y‖^2)
def shape (d : ℕ) (y : P) := rad y ^ (d+1)

theorem fibers (y : P) (w : R d) :
    (cut d).symm (y,w) ∈ ball 0 1 ↔ w ∈ ball 0 (rad y) := by
  have h := cut_norm ((cut d).symm (y,w))
  rw [proj,MeasurableEquiv.apply_symm_apply] at h
  rw [mem_ball_zero_iff,mem_ball_zero_iff,rad,Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro he <;> nlinarith [norm_nonneg ((cut d).symm (y,w))]

def vr (d : ℕ) := volume.real (ball (0:R d) 1)
def vy (d : ℕ) := volume.real (ball (0:Y d) 1)

theorem vr_pos (d : ℕ) : 0 < vr d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:R d) zero_lt_one).ne' measure_ball_ne_top

theorem vy_pos (d : ℕ) : 0 < vy d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:Y d) zero_lt_one).ne' measure_ball_ne_top

theorem projection (d : ℕ) {f : P → ℝ} (hf : Continuous f) :
    (∫ y, f (proj y) ∂law d) = (vr d / vy d) * ∫ z, shape d z*f z := by
  let A := ball (0:Y d) 1
  let g := A.indicator (fun y => f (proj y))
  have hi : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
    (((hf.comp (proj_cont d)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have hm := (cut_volume d).symm (cut d)
  have hh : (∫ y, g y) = vr d * ∫ z, shape d z*f z := by
    rw [← hm.integral_comp' g,
      integral_prod (fun z => g ((cut d).symm z)) (hm.integrable_comp_of_integrable hi),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    have he : (fun w => g ((cut d).symm (z,w))) =
        (ball (0:R d) (rad z)).indicator (fun _ => f z) := by
      funext w
      unfold g A
      by_cases hw : w ∈ ball 0 (rad z)
      · rw [indicator_of_mem ((fibers z w).mpr hw) _,indicator_of_mem hw]
        simp [proj]
      rw [indicator_of_notMem (mt (fibers z w).mp hw),indicator_of_notMem hw]
    rw [he,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,measureReal_def,
      Measure.addHaar_ball volume _ (by unfold rad; positivity),finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold rad; positivity)]
    unfold shape vr
    rw [measureReal_def]
    ring
  unfold g A at hh
  rw [integral_indicator measurableSet_ball] at hh
  unfold law wilsonBallMeasure ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,hh,vy,measureReal_def]
  ring

theorem radial (g : ℝ → ℝ) :
    (∫ z : P, g (‖z‖^2)) = π * ∫ v in Ioi (0:ℝ), g v := by
  have he := integral_comp_rpow_Ioi g (p:=2) (by norm_num)
  norm_num [smul_eq_mul] at he
  simp_rw [mul_assoc] at he
  rw [integral_const_mul] at he
  rw [integral_fun_norm_addHaar (E:=P) volume (fun r => g (r^2)),← he,measureReal_def,
    EuclideanSpace.volume_ball_fin_two]
  simp only [P,finrank_euclideanSpace_fin,Nat.reduceSub,pow_one,smul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat,ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal pi_pos.le]
  ring

theorem rad_integral {m : ℕ} (hm : 0 < m) :
    (∫ z : P, rad z ^ m) = 2*π/(m+2) := by
  rw [show (fun z : P => rad z ^ m) = fun z => (√(1-‖z‖^2))^m by rfl,
    radial (fun v => (√(1-v))^m)]
  have he : (fun v : ℝ => (√(1-v))^m) =
      (Iio (1:ℝ)).indicator (fun v => (1-v)^((m:ℝ)/2)) := by
    funext v
    by_cases hv : v ∈ Iio (1:ℝ)
    · rw [indicator_of_mem hv,sqrt_eq_rpow,← Real.rpow_mul_natCast (sub_nonneg.mpr (mem_Iio.mp hv).le)]
      congr 1; ring
    have h : 1-v ≤ 0 := sub_nonpos.mpr (le_of_not_gt hv)
    rw [indicator_of_notMem hv,sqrt_eq_zero_of_nonpos h,zero_pow hm.ne']
  have hm' : 0 < (m:ℝ)/2+1 := by positivity
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,inter_comm,
    Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun v => v^((m:ℝ)/2)) 1]
  norm_num only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith)),one_rpow,Real.zero_rpow hm'.ne']
  field_simp
  ring

def dim (d : ℕ) : ℝ := (d:ℝ)+3

theorem ratio (d : ℕ) : vr d / vy d = dim d/(2*π) := by
  have h := projection d (continuous_const (y:=(1:ℝ)))
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_one,shape,rad_integral (Nat.succ_pos d)] at h
  unfold dim
  push_cast at h
  rw [eq_div_iff (by positivity)]
  rw [← mul_div_assoc,eq_div_iff (by positivity)] at h
  linarith

theorem shape_sq (d : ℕ) :
    (∫ z, shape d z ^ 2) = π/(dim d-1) := by
  simp only [shape,← pow_mul,rad_integral (by omega : 0 < (d+1)*2),dim]
  push_cast
  have hh : (d:ℝ)+3-1 ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  field_simp
  ring

end UV.PairPlane
