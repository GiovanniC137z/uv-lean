import UV.AxialNuclear

/-! Both angular inverses act on the same Hilbert direct sum of the literal complex radial spaces. -/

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

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


def G (d : ℝ) : ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  if h : d=0 then neutralComplexGreen else complexGreen
    (by have := abs_pos.mpr h;positivity : 0 < |d| / 3)

theorem G_embed (d : ℝ) (f : RealRadialL2) :
    G d (complexEmbed f)=complexEmbed (shiftedGreen d f) := by
  unfold G shiftedGreen
  split
  · exact neutralComplexGreen_complexEmbed f
  · exact complexGreen_complexEmbed _ f

theorem eigen_nn (A : Channel d) (i : A.index) : 0≤A.eigenvalue i :=
  (inv_pos.mp (channel_rate_pos A i)).le

theorem F_le (d : ℝ) : F d ≤ 1/10 := by
  have B := shiftBasis d
  letI := countable B
  rw [←F_zero,←(trace d B.basis).tsum_eq,←(trace 0 B.basis).tsum_eq]
  exact (trace d B.basis).summable.tsum_le_tsum
    (fun i => ordered (by simp : |(0:ℝ)|≤|d|) (B.basis i)) (trace 0 B.basis).summable

theorem G_cost (A : Channel d) : NuclearCost A.index (G d) (F d) := by
  have e (i) : G d (complexRadialBasis A.basis i)=(A.eigenvalue i : ℂ) • complexRadialBasis A.basis i := by
    rw [complexRadialBasis_apply,G_embed,A.eigenvector,map_smul,Complex.coe_smul]
  simpa only [abs_of_nonneg (eigen_nn A _),(spectrum A).tsum_eq] using
    signed_cost _ e (spectrum A).summable

theorem G_contraction (d : ℝ) (f : ComplexRadialL2) : ‖G d f‖≤‖f‖ :=
  (G d).le_opNorm f |>.trans <| mul_le_of_le_one_left (norm_nonneg _)
    ((norm_nuclear (G_cost (shiftBasis d))).trans ((F_le _).trans (by norm_num)))

abbrev Circle := lp (fun _ : ℤ => ComplexRadialL2) 2

theorem action_summable (a : ℝ) (x : Circle) :
    Summable (fun j : ℤ => ‖G (j-a) (x j)‖ ^ (2:ℝ≥0∞).toReal) :=
  (lp.hasSum_norm (by norm_num) x).summable.of_nonneg_of_le (fun _ => by positivity)
    fun _ => Real.rpow_le_rpow (norm_nonneg _) (G_contraction _ _) ENNReal.toReal_nonneg

def action (a : ℝ) : Circle →ₗ[ℂ] Circle where
  toFun x := ⟨_,memℓp_gen (action_summable a x)⟩
  map_add' x y := by apply lp.ext;funext j;exact map_add (G (j-a)) (x j) (y j)
  map_smul' c x := by apply lp.ext;funext j;exact map_smul (G (j-a)) c (x j)

def inverse (a : ℝ) : Circle →L[ℂ] Circle :=
  (action a).mkContinuous 1 fun x => by
    rw [one_mul]
    apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _)
    refine ((action_summable a x).tsum_le_tsum ?_ (lp.hasSum_norm (by norm_num) x).summable).trans_eq
      (lp.hasSum_norm (by norm_num) x).tsum_eq
    exact fun _ => Real.rpow_le_rpow (norm_nonneg _) (G_contraction _ _) ENNReal.toReal_nonneg

theorem inverse_apply (a : ℝ) (x : Circle) (j : ℤ) :
    inverse a x j=G (j-a) (x j) := rfl

end UV.AxialGreen
