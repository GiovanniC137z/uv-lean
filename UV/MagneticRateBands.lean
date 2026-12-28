import UV.MagneticRateBudget

/-! The fibre evolution is integrated over the continuous horizontal plane
and over every Landau level in the other plane. The free comparison uses
two continuous planes. The moment series is summed in operator norm
before any normal endpoint is contracted. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {t x b : ℝ}

def fibre (m : Medium) (x t : ℝ) : NOp :=
  ∑' n,poisson m.M t n x • ordered m.W n t

def bandHeat (m : Medium) (B : Band b) (t : ℝ) : NOp :=
  B.scale • ∫ x,fibre m x t ∂B.μ

def lossOp (m : Medium) (b t : ℝ) : NOp :=
  bandHeat m (horizontal 0) t - bandHeat m (horizontal b) t

theorem fibre_major (ht : 0<t) (hx : 0≤x) (n : ℕ) :
    ‖poisson m.M t n x • ordered m.W n t‖ ≤ m.D^n*poisson m.M t n x := by
  rw [norm_smul,Real.norm_of_nonneg (poisson_nn _ ht hx _),mul_comm (poisson m.M t n x)]
  have h := m.op_est ht n
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_right h (poisson_nn _ ht hx n)

theorem fibre_sum (ht : 0<t) (hx : 0≤x) :
    HasSum (fun n => poisson m.M t n x • ordered m.W n t) (fibre m x t) :=
  (Summable.of_norm_bounded (poisson_sum m.M t x m.D).summable (fibre_major m ht hx)).hasSum

theorem fibre_est (ht : 0<t) (hx : 0≤x) :
    ‖fibre m x t‖ ≤ exp (-(t*(m.M-m.D))*x) := by
  have hp := poisson_sum m.M t x m.D
  have h := hp.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fibre_major m ht hx)
  exact (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fibre_major m ht hx) hp.summable).trans_eq hp.tsum_eq)

theorem fibre_integrable (B : Band b) (ht : 0<t) :
    Integrable (fun x => fibre m x t) B.μ := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  refine (B.finite _ (mul_pos ht (sub_pos.mpr m.decay))).mono' ?_
    (B.support.mono fun _ hx => fibre_est m ht hx)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun N x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) ?_
    (B.support.mono fun _ hx => (fibre_sum m ht hx).tendsto_sum_nat)
  intro N
  exact (show Continuous (fun x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) by
    unfold poisson;fun_prop).aestronglyMeasurable

theorem band_sum (B : Band b) (ht : 0<t) :
    HasSum (fun n => moment B m.M t n • ordered m.W n t) (bandHeat m B t) := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  have hh : HasSum
      (fun n => ∫ x,poisson m.M t n x • ordered m.W n t ∂B.μ)
      (∫ x,fibre m x t ∂B.μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n x => m.D^n*poisson m.M t n x)
    · intro n
      exact (show Continuous (fun x => poisson m.M t n x • ordered m.W n t) by
        unfold poisson;fun_prop).aestronglyMeasurable
    · exact fun n => B.support.mono fun _ hx => fibre_major m ht hx n
    · exact .of_forall fun x => (poisson_sum m.M t x m.D).summable
    · simp_rw [(poisson_sum m.M t _ m.D).tsum_eq]
      exact B.finite _ (mul_pos ht (sub_pos.mpr m.decay))
    exact B.support.mono fun _ hx => fibre_sum m ht hx
  refine (hh.const_smul B.scale).congr_fun ?_
  intro n
  rw [moment,integral_smul_const,mul_smul]

theorem loss_sum_op (ht : 0<t) (b : ℝ) :
    HasSum (fun n => momentLoss b m.M t n • ordered m.W n t) (lossOp m b t) := by
  simp only [momentLoss,sub_smul,lossOp]
  exact (band_sum m (horizontal 0) ht).sub (band_sum m (horizontal b) ht)

theorem horizontal_quadratic (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • lossOp m b t)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) := by
  apply (moment_quadratic (A:=fun n => ordered m.W n t) ht m.pos m.decay
    (m.op_est ht)).congr'
  exact .of_forall fun b => congrArg ((b^2)⁻¹ • ·) (loss_sum_op m ht b).tsum_eq

theorem magnetic_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • ((analyticLoss.coeff k*t^k) •
      word m.M (fun n => ordered m.W n t) k)) (lossOp m b t) := by
  rw [←(loss_sum_op m ht b).tsum_eq]
  exact analyticLoss.lift ht m.pos m.decay (m.op_est ht) h

end UV.HorizontalField
