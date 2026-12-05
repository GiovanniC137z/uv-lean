import UV.EuclideanLatticeGaussianLimit
import UV.AdvanceCurvatureVacuum
import UV.HeatLinkSoftNovSewing
import UV.DepthAsymptotics
import UV.CurvatureFermiIntegrals

/-! Short-depth Riemann sums on the mean-zero four-torus of a fixed sector plane. -/
noncomputable section
namespace UV.CurvatureDepthLattice
open MeasureTheory Filter Set Real EuclideanLattice
open FurtherCurvatureShell FurtherCurvatureLine FurtherCurvatureDeterminant RevisionCurvatureDeterminant
open scoped Topology

private theorem grid_norm {d : ℝ} (hd : 0 < d) (k : TorusMode) :
    ‖gridPoint d k‖ = d * latticeFrequency k := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd.le (sqrt_nonneg _))).mp
  change ‖gridPoint d k‖ ^ 2 = (d * latticeFrequency k)^2
  have hsq : (latticeFrequency k)^2 = ∑ i, (k i:ℝ)^2 := Real.sq_sqrt (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hsq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖d*(k i:ℝ)‖^2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow]

private def bound (p : Point 4) : ℝ :=
  exp (-(2 * (1/6:ℝ) * ‖p‖)) + 36 * HeatLinkMarks.photon (1/6) p

private theorem bound_integrable : Integrable bound := by
  obtain ⟨hp, _, _, he⟩ := HeatLinkMarks.continuum_soft_edge_budgets (a:=1/6) (by norm_num)
  exact he.add (hp.const_mul 36)

private theorem mesh_limit (p : Point 4) :
    Tendsto (fun d => cellPoint d p) (𝓝[>] 0) (𝓝 p) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have mesh : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := mesh.const_mul 5
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [norm_sub_rev]
  exact_mod_cast cell_point_distance (show 0 < d from hd) p

/-- Removing the zero mode controls even the inverse-square profile. In every
nonzero cell its sample radius is at least the mesh size. -/
theorem radial_mesh_limit (f : ℝ → ℝ) (hm : Measurable f) (hz : f 0 = 0)
    (hc : ∀ r, 0 < r → ContinuousAt f r)
    (cap : ∀ r, 0 < r → |f r| ≤ (1 + (r^2)⁻¹) * exp (-2*r)) :
    Tendsto (fun d => d^4 * ∑' k : TorusMode, f (d * latticeFrequency k))
      (𝓝[>] 0) (𝓝 (∫ p : Point 4, f ‖p‖)) := by
  have sm (d : ℝ) : Measurable (fun p : Point 4 => f ‖cellPoint d p‖) :=
    hm.comp (continuous_norm.measurable.comp (cell_point_measurable d))
  have ae_nonzero : ∀ᵐ p : Point 4, p ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  have major {d : ℝ} (hd : 0 < d) : ∀ᵐ p : Point 4, ‖f ‖cellPoint d p‖‖ ≤ bound p := by
    filter_upwards [ae_nonzero] with p hp
    let k := gridIndex d p
    let q := cellPoint d p
    have hq : ‖q‖ = d*latticeFrequency k := grid_norm hd k
    have nonnegB : 0 ≤ bound p := by unfold bound HeatLinkMarks.photon; positivity
    rw [Real.norm_eq_abs]
    change |f ‖q‖| ≤ _
    by_cases hk : k = 0
    · simpa [hq,hk,latticeFrequency,hz] using nonnegB
    have hfreq : 1 ≤ latticeFrequency k :=
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero hk))).trans (latticeHeight_le_latticeFrequency k)
    have dq : d ≤ ‖q‖ := hq ▸ le_mul_of_one_le_right hd.le hfreq
    have qp : ‖p‖ ≤ 6*‖q‖ := by
      have hdist := cell_point_distance hd p
      change ‖p-q‖ ≤ ((4:ℝ)+1)*d at hdist
      have tri := norm_add_le (p-q) q
      rw [sub_add_cancel] at tri
      linarith
    have pp := norm_pos_iff.mpr hp
    have qq := hd.trans_le dq
    have inv : (‖q‖^2)⁻¹ ≤ 36/(‖p‖^2) := by
      rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      nlinarith only [pow_le_pow_left₀ pp.le qp 2]
    have ex : exp (-2*‖q‖) ≤ exp (-(2*(1/6:ℝ)*‖p‖)) :=
      exp_le_exp.mpr (by linarith)
    calc |f ‖q‖| ≤ _ := cap _ qq
         _ ≤ (1+36/‖p‖^2)*exp (-(2*(1/6:ℝ)*‖p‖)) := by gcongr
         _ = bound p := by unfold bound HeatLinkMarks.photon; ring
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have lim : Tendsto (fun d => ∫ p : Point 4, f ‖cellPoint d p‖) (𝓝[>] 0) (𝓝 (∫ p : Point 4, f ‖p‖)) := tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun d => (sm d).aestronglyMeasurable)
    (pos.mono fun d hd => major hd) bound_integrable
    (ae_nonzero.mono fun p hp => (hc _ (norm_pos_iff.mpr hp)).tendsto.comp (mesh_limit p).norm)
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hi := bound_integrable.mono' (sm d).aestronglyMeasurable (major hd')
  have h := (grid_integral hd' (fun p : Point 4 => f ‖p‖) hi).tsum_eq
  simpa only [tsum_mul_left, grid_norm hd'] using h.symm

private def logProfile (r : ℝ) : ℝ := if r = 0 then 0 else log (1 + exp (-2*r))
private def edgeProfile (r : ℝ) : ℝ := (exp (2*r)+1)⁻¹ / r^2

private theorem radial_four (f : ℝ → ℝ) :
    (∫ p : Point 4, f ‖p‖) = 2*π^2 * ∫ r in Ioi 0, r^3*f r := by
  rw [integral_fun_norm_addHaar (E:=Point 4) volume f, fourDimensional_unitBall_volume]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The positive-depth determinant of all nonzero torus modes, rescaled by
the fourth power of the depth, has the stated four-dimensional radial limit. -/
theorem determinant_radial_limit (n : ℕ) :
    Tendsto (fun d => d^4 * (-log (fullDeterminant n d))) (𝓝[>] 0)
      (𝓝 (2*π^2*(n:ℝ) * ∫ r in Ioi 0, r^3 * log (1+exp (-2*r)))) := by
  have h := radial_mesh_limit logProfile (by
    unfold logProfile
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)) (by simp [logProfile])
    (fun r hr => by
      apply ContinuousAt.congr_of_eventuallyEq (f := fun x => log (1+exp (-2*x)))
      · fun_prop (disch := positivity)
      · filter_upwards [lt_mem_nhds hr] with x hx
        simp [logProfile,ne_of_gt hx])
    (fun r hr => by
      rw [logProfile, if_neg hr.ne', abs_of_nonneg (log_nonneg (by linarith [exp_pos (-2*r)]))]
      apply (show log (1 + exp (-2*r)) ≤ exp (-2*r) by
        simpa using log_le_sub_one_of_pos (show 0 < 1 + exp (-2*r) by positivity)).trans
      exact le_mul_of_one_le_left (exp_nonneg _) (by linarith [inv_nonneg.mpr (sq_nonneg r)]))
  have hi : (∫ p : Point 4, logProfile ‖p‖) = 2*π^2 * ∫ r in Ioi 0, r^3*log (1+exp (-2*r)) := by
    rw [radial_four]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by simp [logProfile,ne_of_gt (show 0 < r from hr)]
  rw [hi] at h
  rw [show 2*π^2*(n:ℝ) * (∫ r in Ioi 0, r^3 * log (1+exp (-2*r))) =
    (n:ℝ) * (2*π^2 * ∫ r in Ioi 0, r^3 * log (1+exp (-2*r))) by ring]
  apply (h.const_mul (n:ℝ)).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  rw [fullDeterminant,if_neg hd'.ne',log_exp]
  have term (k : TorusMode) : logProfile (d*latticeFrequency k) = log (1+depthSpectrum d k) := by
    by_cases hk : k=0
    · simp [hk,logProfile,depthSpectrum,latticeFrequency]
    have hr : 0 < latticeFrequency k := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero hk))).trans_le (latticeHeight_le_latticeFrequency k)
    simp [logProfile,depthSpectrum,hk,mul_ne_zero hd'.ne' hr.ne',mul_assoc]
  simp_rw [term]
  ring

/-- The mean-zero edge sum has a quadratic short-depth divergence, with
the exact radial coefficient of the torus curvature covariance. -/
theorem edge_radial_limit :
    Tendsto (fun d => d^2 * ∑' k : TorusMode, curvatureLine d k) (𝓝[>] 0)
      (𝓝 (2*π^2 * ∫ r in Ioi 0, r/(exp (2*r)+1))) := by
  have h := radial_mesh_limit edgeProfile (by unfold edgeProfile; fun_prop) (by simp [edgeProfile])
    (fun r hr => by unfold edgeProfile; fun_prop (disch := positivity))
    (fun r hr => by
      have hi : (exp (2*r)+1)⁻¹ ≤ exp (-2*r) := by
        rw [show -2*r= -(2*r) by ring,exp_neg]
        exact inv_anti₀ (exp_pos _) (by linarith)
      rw [edgeProfile,abs_of_nonneg (by positivity),div_eq_mul_inv]
      calc _ ≤ exp (-2*r)*(r^2)⁻¹ := by gcongr
           _ ≤ _ := by nlinarith only [exp_nonneg (-2*r)])
  have hi : (∫ p : Point 4, edgeProfile ‖p‖) = 2*π^2 * ∫ r in Ioi 0, r/(exp (2*r)+1) := by
    rw [radial_four]; congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    unfold edgeProfile
    field_simp
  rw [hi] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  rw [←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · simp [hk,edgeProfile,curvatureLine,curvatureCovariance,latticeFrequency]
  have hr : 0 < latticeFrequency k := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero hk))).trans_le (latticeHeight_le_latticeFrequency k)
  rw [edgeProfile,curvatureLine,curvatureCovariance,show -2*d*latticeFrequency k = -(2*(d*latticeFrequency k)) by ring, exp_neg]
  have he := exp_pos (2*(d*latticeFrequency k))
  field_simp

/-- Exact leading coefficient in the negative logarithm of the unrestricted
determinant. The limit is taken through strictly positive common depths. -/
theorem determinant_small_depth (n : ℕ) :
    Tendsto (fun d => d^4 * (-log (fullDeterminant n d))) (𝓝[>] 0)
      (𝓝 (45*π^2/64 * (n:ℝ) * (riemannZeta 5).re)) := by
  convert determinant_radial_limit n using 2
  rw [curvature_fermi_log_radial]
  ring

/-- Exact leading coefficient of the one-line contraction over the same
mean-zero momentum lattice. -/
theorem tadpole_small_depth :
    Tendsto (fun d => d^2 * ∑' k : TorusMode, curvatureLine d k) (𝓝[>] 0)
      (𝓝 (π^4/24)) := by
  convert edge_radial_limit using 2
  rw [curvature_fermi_edge_radial]
  ring

/-- The vacuum expectation in the actual depth-dependent Gaussian has quartic
short-depth cost. The coefficient is positive for every nonzero color bracket. -/
theorem vacuum_small_depth {n : ℕ} (B : Fin n → Fin n → Fin n → ℝ) :
    Tendsto (fun d => d^4 * ∫ Y, AdvanceCurvatureVacuum.depthBracketPotential B d Y
      ∂NextCurvatureLaw.depthGaussian n d) (𝓝[>] 0)
      (𝓝 ((1/2 : ℝ) * AdvanceCurvatureVacuum.colorBracketSquare B * (π^4/24)^2)) := by
  have h := (tadpole_small_depth.pow 2).const_mul ((1/2:ℝ)*AdvanceCurvatureVacuum.colorBracketSquare B)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  rw [AdvanceCurvatureVacuum.continuum_vacuum_depthGaussian B hd']
  have hsum : (∑' k : NextCurvatureLaw.MeanZeroMode, curvatureLine d k) = ∑' k : TorusMode, curvatureLine d k := by
    apply tsum_subtype_eq_of_support_subset
    intro k hk he
    exact hk (by simp [he,curvatureLine,curvatureCovariance,latticeFrequency])
  rw [hsum]
  ring

end UV.CurvatureDepthLattice
