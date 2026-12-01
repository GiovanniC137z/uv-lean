import UV.NeutralTipRadialForm
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Absolute value decreases the closed real neutral radial energy.
The proof works in the actual derivative coordinates of the quartic form. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology ContDiff
open private UV.OpticalPairVolume.neutralSmoothEnergy UV.OpticalPairVolume.dense_neutral_energy from UV.NeutralTipRadialForm
open private UV.OpticalPairVolume.radialUnit UV.OpticalPairVolume.radial_unit_coe from UV.NeutralTipRadialInverse

private theorem bounded_energy_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E→L[ℝ] E) (u : E) {C : ℝ}
    (hc : 0≤C) (test : ∀ x : E, |⟪u,x⟫_ℝ|≤C*‖U.adjoint x‖) :
    ∃ y : E,U y=u ∧ ‖y‖≤C := by
  let R := LinearMap.range U.adjoint.toLinearMap
  have co (z : R) : ∃ x : E,U.adjoint x = z.val := z.property
  choose x eqn using co
  have eq (v w : E) (h : U.adjoint v=U.adjoint w) : ⟪u,v⟫_ℝ=⟪u,w⟫_ℝ := by
    have b := test (v-w)
    rw [map_sub,h,sub_self,norm_zero,mul_zero,inner_sub_right] at b
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  let F : R →ₗ[ℝ] ℝ := {
    toFun := fun z => ⟪u,x z⟫_ℝ
    map_add' v w := by
      rw [←inner_add_right]
      apply eq
      rw [eqn,map_add,eqn,eqn]
      rfl
    map_smul' a v := by
      rw [RingHom.id_apply,smul_eq_mul,←real_inner_smul_right]
      apply eq
      rw [eqn,map_smul,eqn]
      rfl }
  have hF (z : R) : ‖F z‖≤C*‖z‖ := by
    change |⟪u,x z⟫_ℝ|≤C*‖z.val‖
    simpa only [eqn] using test (x z)
  let L := F.mkContinuous C hF
  obtain ⟨L',lext,lnorm⟩ := Real.exists_extension_norm_eq R L
  let y := (InnerProductSpace.toDual ℝ E).symm L'
  refine ⟨y,?_,?_⟩
  · apply ext_inner_right ℝ
    intro z
    have zz : U.adjoint z∈R := LinearMap.mem_range_self _ z
    rw [←U.adjoint_inner_right]
    change ⟪y,U.adjoint z⟫_ℝ=_
    rw [InnerProductSpace.toDual_symm_apply,show L' (U.adjoint z)=L ⟨U.adjoint z,zz⟩ from lext ⟨_,zz⟩]
    apply eq
    exact eqn _
  · rw [show ‖y‖=‖L'‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map _,lnorm]
    exact F.mkContinuous_norm_le hc hF

private theorem lipschitz_real_abs : LipschitzWith 1 (abs : ℝ→ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  exact abs_abs_sub_abs_le_abs_sub x y

def radialAbs (f : RealRadialL2) : RealRadialL2 := lipschitz_real_abs.compLp abs_zero f

theorem radial_abs_coe (f : RealRadialL2) :
    (radialAbs f:ℝ→ℝ) =ᵐ[radialMeasure] fun r => |f r| := lipschitz_real_abs.coeFn_compLp abs_zero f

private theorem smooth_abs_transfer {ψ : ℝ→ℝ} (cp : ContDiff ℝ ∞ ψ) (wall : ψ 1=0) (v : RealRadialL2) :
    |⟪radialAbs (neutralVolterra (neutralEnergyCoordinate ψ cp)),v⟫_ℝ| ≤
      ‖neutralEnergyCoordinate ψ cp‖ * ‖neutralVolterra.adjoint v‖ := by
  let f := neutralEnergyCoordinate ψ cp
  let U := neutralVolterra
  let φ := fun (ε x : ℝ) => sqrt (x^2+ε^2)-ε
  have sm (ε : ℝ) (he : 0<ε) : ContDiff ℝ ∞ (φ ε) := by
    have arg : ContDiff ℝ ∞ (fun x : ℝ => x^2+ε^2) := by fun_prop
    exact (arg.sqrt (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he)).ne')).sub contDiff_const
  have der (ε : ℝ) (he : 0<ε) (x : ℝ) :
      HasDerivAt (φ ε) (x/sqrt (x^2+ε^2)) x := by
    have pos : 0<x^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he)
    convert (((hasDerivAt_pow 2 x).add_const (ε^2)).sqrt pos.ne').sub_const ε using 1
    dsimp
    field_simp [(sqrt_pos.mpr pos).ne']
  have lip (ε : ℝ) (he : 0<ε) (x : ℝ) : |deriv (φ ε) x|≤1 := by
    rw [(der ε he x).deriv,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    apply (div_le_one (sqrt_pos.mpr (by positivity))).mpr
    rw [←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have approx (ε : ℝ) (he : 0<ε) (x : ℝ) : abs (φ ε x - |x|) ≤ ε := by
    have a : |x|≤sqrt (x^2+ε^2) := by rw [←sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have b : sqrt (x^2+ε^2)≤|x|+ε := by
      refine sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) he.le,?_⟩
      nlinarith only [sq_abs x,mul_nonneg (abs_nonneg x) he.le]
    exact abs_le.mpr ⟨by dsimp [φ]; linarith only [a],by dsimp [φ]; linarith only [b,he]⟩
  let ε := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  let ψn := fun n => φ (ε n) ∘ ψ
  have cn n : ContDiff ℝ ∞ (ψn n) := (sm _ (hp n)).comp cp
  let fn := fun n => neutralEnergyCoordinate (ψn n) (cn n)
  have prof n : ψn n 1=0 := by simp [ψn,wall,φ,sqrt_sq (hp n).le]
  have hn (n : ℕ) : ‖fn n‖≤‖f‖ := by
    have eqn : ‖f‖=1*‖f‖ := by rw [one_mul]
    rw [eqn]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have d := (contDiff_infty_iff_deriv.mp cp).2.continuous
    have dn := (contDiff_infty_iff_deriv.mp (cn n)).2.continuous
    filter_upwards [regularRadial_coe (fun r => -(r^2*deriv ψ r)) (by fun_prop),
      regularRadial_coe (fun r => -(r^2*deriv (ψn n) r)) (by fun_prop)] with r hr hn'
    rw [show fn n r=_ from hn',show f r=_ from hr,one_mul,
      show deriv (ψn n) r=deriv (φ (ε n)) (ψ r)*deriv ψ r from
        ((der (ε n) (hp n) (ψ r)).comp r ((cp.differentiable (by simp) r).hasDerivAt)).deriv.trans
          (by rw [(der (ε n) (hp n) (ψ r)).deriv])]
    simp only [norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (lip _ (hp n) _)) (norm_nonneg _)
  have reads {χ : ℝ→ℝ} (c : ContDiff ℝ ∞ χ) (wall : χ 1=0) :
      (U (neutralEnergyCoordinate χ c):ℝ→ℝ) =ᵐ[radialMeasure] fun r => r^2*χ r := by
    change (neutralVolterra (neutralEnergyCoordinate χ c):ℝ→ℝ) =ᵐ[radialMeasure] _
    have q : neutralVolterra (neutralEnergyCoordinate χ c) =
        regularRadial (fun r => r^2*χ r) (continuous_id.pow 2 |>.mul c.continuous) :=
      neutral_volterra_reconstruct (fun r => (c.differentiable (by simp) r).hasDerivAt)
        ((contDiff_infty_iff_deriv.mp c).2.continuous) wall
    rw [q]
    exact regularRadial_coe _ _
  have close (n : ℕ) : ‖U (fn n)-radialAbs (U f)‖≤ε n*‖UV.OpticalPairVolume.radialUnit‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (U (fn n)) (radialAbs (U f)),reads (cn n) (prof n),reads cp wall,radial_abs_coe (U f),
      UV.OpticalPairVolume.radial_unit_coe,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r h1 h2 h3 h4 h5 hr
    rw [h1,Pi.sub_apply,h2,h4,h3,h5,norm_one,mul_one,abs_mul,abs_of_nonneg (sq_nonneg r),
      ←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (approx _ (hp n) (ψ r)) (sq_nonneg r)).trans
      (mul_le_of_le_one_left (hp n).le (pow_le_one₀ hr.1.le hr.2))
  have hit : Tendsto (fun n => U (fn n)) atTop (𝓝 (radialAbs (U f))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) close
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,one_div,zero_mul] using h.mul_const ‖UV.OpticalPairVolume.radialUnit‖
  have bt (n : ℕ) : |⟪U (fn n),v⟫_ℝ|≤‖f‖*‖U.adjoint v‖ := by
    rw [←U.adjoint_inner_right]
    exact (norm_inner_le_norm (𝕜:=ℝ) (fn n) (U.adjoint v)).trans (mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _))
  exact le_of_tendsto ((continuous_id.inner continuous_const).abs.tendsto _ |>.comp hit) (.of_forall bt)

/-- Taking the modulus of a real neutral radial state preserves the
Friedrichs form domain and decreases its weighted derivative energy. -/
theorem neutral_friedrichs_modulus (f : RealRadialL2) :
    ∃ g : RealRadialL2,neutralVolterra g=radialAbs (neutralVolterra f) ∧ ‖g‖≤‖f‖ := by
  apply bounded_energy_preimage neutralVolterra _ (norm_nonneg f)
  intro v
  let P := fun f : RealRadialL2 => |⟪radialAbs (neutralVolterra f),v⟫_ℝ| ≤ ‖f‖ * ‖neutralVolterra.adjoint v‖
  change P f
  apply UV.OpticalPairVolume.dense_neutral_energy.induction (P:=P) _ _ f
  · rintro x ⟨ψ,c,s,rfl⟩
    exact smooth_abs_transfer c (image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (s h).2))) v
  · have c : Continuous radialAbs := lipschitz_real_abs.continuous_compLp abs_zero
    exact isClosed_le (((c.comp neutralVolterra.continuous).inner continuous_const).abs)
      (continuous_norm.mul continuous_const)


/-- Every real variational solution for a nonnegative radial potential
preserves the sign of its forcing. The form term can be a capped Coulomb
potential on the actual Volterra form domain. -/
theorem neutral_weak_resolvent_nonnegative (w f : RealRadialL2) (V : ℝ→ℝ)
    (hV : 0≤ᵐ[radialMeasure] V) (hf : 0≤ᵐ[radialMeasure] (f:ℝ→ℝ))
    (weak : ∀ z : RealRadialL2, ⟪w,z⟫_ℝ+(∫ r,V r*neutralVolterra w r*neutralVolterra z r ∂radialMeasure) =
      ⟪f,neutralVolterra z⟫_ℝ) :
    0≤ᵐ[radialMeasure] (neutralVolterra w:ℝ→ℝ) := by
  obtain ⟨g,hg,ng⟩ := neutral_friedrichs_modulus w
  let U := neutralVolterra
  have he : ∀ᵐ r ∂radialMeasure,U (g-w) r=|U w r|-U w r := by
    rw [map_sub,hg]
    filter_upwards [Lp.coeFn_sub (radialAbs (U w)) (U w),radial_abs_coe (U w)] with r h1 h2
    change (radialAbs (U w)-U w) r=|U w r|-U w r
    rw [h1,Pi.sub_apply,h2]
  have positive : 0≤⟪f,U (g-w)⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf,he] with r h1 h2
    change 0≤(U (g-w) r)*f r
    rw [h2]
    exact mul_nonneg (sub_nonneg.mpr (le_abs_self _)) h1
  have cost : (∫ r,V r*U w r*U (g-w) r ∂radialMeasure)≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hV,he] with r hp hh
    rw [hh]
    rcases le_total (U w r) 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp h) (sub_nonneg.mpr (le_abs_self _))
    · simp [abs_of_nonneg h]
  have eq := weak (g-w)
  have ng' := pow_le_pow_left₀ (norm_nonneg _) ng 2
  change ⟪w,g-w⟫_ℝ + (∫ r,V r*U w r*U (g-w) r ∂radialMeasure)=⟪f,U (g-w)⟫_ℝ at eq
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at eq
  have e : ‖g-w‖^2≤0 := by
    rw [norm_sub_sq_real,show ⟪g,w⟫_ℝ=⟪w,g⟫_ℝ from real_inner_comm w g]
    linarith only [eq,positive,cost,ng']
  have same : g=w := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [e,norm_nonneg (g-w)]))
  rw [same] at hg
  filter_upwards [radial_abs_coe (U w)] with r hr
  have v : U w r=|U w r| := congrArg (fun h : RealRadialL2 => h r) hg |>.trans hr
  exact v ▸ abs_nonneg _

end UV.OpticalPairVolume
