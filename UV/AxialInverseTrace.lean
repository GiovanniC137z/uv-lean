import UV.AxialGreenLaplace

/-! The spectral sum equals the diagonal integral in every complete basis. This identifies F for the literal inverse at each real parameter. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

def F (d : ℝ) := (1/5)*∫ v in Ioi 0, price d v

theorem F_eq (d : ℝ) : (bill d).toReal=F d := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] price d :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hv => price_nn _ hv
  rw [diagonal_price,← ofReal_integral_eq_lintegral_ofReal (price_int d) hn,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),F]

theorem green_nn (d : ℝ) (f : RealRadialL2) : 0≤⟪f,shiftedGreen d f⟫_ℝ := by
  rw [green_pair]
  exact integral_nonneg fun _ => mul_self_nonneg _

theorem trace (d : ℝ) {ι : Type*} [Countable ι] (B : HilbertBasis ι ℝ RealRadialL2) :
    HasSum (fun i => ⟪B i,shiftedGreen d (B i)⟫_ℝ) (F d) := by
  have hs := bill_finite d
  rw [←bill_basis d B] at hs
  have he : Summable (fun i => ⟪B i,shiftedGreen d (B i)⟫_ℝ) :=
    (ENNReal.summable_toReal hs.ne).congr fun i => ENNReal.toReal_ofReal (green_nn _ _)
  have hh := F_eq d
  rw [←bill_basis d B,←ENNReal.ofReal_tsum_of_nonneg (fun _ => green_nn _ _) he,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => green_nn _ _)] at hh
  exact hh ▸ he.hasSum

theorem countable (A : Channel d) : Countable A.index := by
  have h := (channel_trace radialFamily A zero_lt_one).summable.countable_support
  have hs : Function.support (heatEntry A 1) = univ := by
    ext i
    rw [Function.mem_support,heat_entry A zero_le_one]
    simp [Real.exp_ne_zero]
  rw [hs] at h
  exact Set.countable_univ_iff.mp h

theorem spectrum (A : Channel d) : HasSum A.eigenvalue (F d) := by
  letI := countable A
  convert trace d A.basis using 1
  funext i
  rw [A.eigenvector i,real_inner_smul_right,real_inner_self_eq_norm_sq,
    A.basis.orthonormal.norm_eq_one,one_pow,mul_one]

theorem inverse_trace (hb : 0≤b) (A : Channel b) :
    HasSum A.eigenvalue ((1/5)*∫ v in Ioi (0:ℝ), exp (-(2*b)*v)*(1+3*v)^(-5/3:ℝ)) := by
  simpa only [F,price,drop,tail,abs_of_nonneg hb] using spectrum A

end UV.AxialGreen
