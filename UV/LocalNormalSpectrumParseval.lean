import UV.LocalNormalSpectrumSupremum

/-! The sharp whole-space multiplier estimate descends to every spatial cube by restriction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

variable (H : Packet h) (m : 0 < M)

theorem sample_formula (w : Space) (x : S) :
    ⟪state H m x,w⟫ = back (weighted M h w) x := by
  rw [L2.inner_def,back]
  apply integral_congr_ae
  filter_upwards [(mode_mem H m x).coeFn_toLp] with k ek
  rw [state,ek,weighted,mode,mode,RCLike.inner_apply,map_mul,osc_minus,
      starRingEnd_self_apply,Complex.conj_ofReal,smul_eq_mul]
  simp only [neg_zero,osc,inner_zero_right,phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul]
  ring

theorem full_sample (w : Space) : MemLp (fun x => ⟪state H m x,w⟫) 2 volume ∧
    (∫ x, ‖⟪state H m x,w⟫‖^2) ≤ ceiling M h * ‖w‖^2 := by
  have a := weighted_L2 H m w
  obtain ⟨p,e⟩ := back_norm (weighted_int H m w) a
  simp_rw [sample_formula]
  refine ⟨p,?_⟩
  rw [e,Free.lp_sq,←integral_const_mul]
  exact integral_mono (a.integrable_norm_pow (p:=2) (by decide))
    (((Lp.memLp w).integrable_norm_pow (p:=2) (by decide)).const_mul _) fun k =>
      (weighted_sq M h w k).le.trans
        (mul_le_mul_of_nonneg_right (density_le m h k) (sq_nonneg _))

theorem spatial_bound (D : Region) (w : Space) :
    (∫ x, ‖⟪state H m x,w⟫‖^2 ∂D.μ) ≤ ceiling M h * ‖w‖^2 := by
  obtain ⟨a,e⟩ := full_sample H m w
  exact (D.integral_bound (fun _ => sq_nonneg _)
    (a.integrable_norm_pow (p:=2) (by decide))).trans e

end UV.LocalNormal.Spectrum
