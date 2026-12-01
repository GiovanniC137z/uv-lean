import UV.RelativeChordConstantProduct
import UV.HeatLinkDeterminantCells

/-! Removal of the cubic spatial volume cutoff in the constant-field
logarithm, with the physical Fourier normalization. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Filter Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.FurtherCurvatureShell
open scoped SchwartzMap Topology Matrix.Norms.L2Operator
open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe from UV.RelativeChordConstantDeterminant
open private soft_log_difference chord_symbol from UV.RelativeChordConstantProduct

private def unitGrid := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private theorem unit_eq : reciprocalBasis zero_lt_one=unitGrid := by
  apply DFunLike.coe_injective
  funext i
  simp only [reciprocalBasis,Module.Basis.isUnitSMul_apply,one_smul,unitGrid]

private theorem unit_volume : volume.real (ZSpan.fundamentalDomain unitGrid)=1 := by
  rw [measureReal_def,measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped unitGrid volume)]
  exact (congrArg ENNReal.toReal (EuclideanSpace.basisFun (Fin 4) ℝ).volume_parallelepiped).trans ENNReal.toReal_one

/-- Ordinary four-volume of the physical position cell dual to spacing d. -/
theorem relative_chord_box_volume {d : ℝ} (hd : 0<d) : cellSize (boxBasis hd)=(2*π/d)^4 := by
  unfold cellSize
  rw [ZSpan.measureReal_fundamentalDomain (boxBasis hd) volume unitGrid,unit_volume,mul_one]
  simp only [boxBasis,unitGrid,Module.Basis.det_isUnitSMul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact abs_of_nonneg (by positivity)

private def gridMode (k : TorusMode) : NormalReciprocalLattice unitGrid :=
  ⟨ChargedDirichlet.modeVector k,by
    have h := (physicalMode zero_lt_one k).property
    simpa only [physicalMode_coe,boxMomentum,one_smul,unit_eq] using h⟩

private theorem grid_bijection : Function.Bijective gridMode := by
  constructor
  · intro k l eqn
    have h := congrArg Subtype.val eqn
    funext i
    exact_mod_cast (show (k i:ℝ)=(l i:ℝ) from congrArg (fun y : OSFourSpace => y i) h)
  · rintro ⟨v,hv⟩
    suffices ∃ k,ChargedDirichlet.modeVector k=v by
      obtain ⟨k,hk⟩ := this; exact ⟨k,Subtype.ext hk⟩
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      refine ⟨Pi.single i 1,?_⟩
      ext j
      simp [unitGrid,ChargedDirichlet.modeVector,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,Pi.single_apply]
    | zero => exact ⟨0,by ext; simp [ChargedDirichlet.modeVector]⟩
    | add x y _ _ hx hy =>
      obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy
      exact ⟨k+l,by ext; simp [ChargedDirichlet.modeVector]⟩
    | smul c x _ h =>
      obtain ⟨k,rfl⟩ := h
      exact ⟨c • k,by ext; simp [ChargedDirichlet.modeVector]⟩

private theorem sample_packet {x y : OSFourSpace} (h : ‖x-y‖≤1) :
    normalPacketWeight x ≤ 2^6*normalPacketWeight y := by
  have tri := norm_sub_le x (x-y)
  rw [sub_sub_cancel] at tri
  have rat : 1+‖y‖≤2*(1+‖x‖) := by linarith only [tri,h,norm_nonneg x]
  dsimp only [normalPacketWeight]
  rw [inv_le_comm₀ (by positivity) (by positivity),mul_inv_rev,inv_inv,←div_eq_mul_inv,div_le_iff₀ (by norm_num)]
  exact (pow_le_pow_left₀ (by positivity) rat 6).trans_eq (by ring)

/-- Riemann sums on the physical reciprocal grid allow a simultaneously
varying external momentum. Both limits can be taken along any common
countably generated filter, with no restriction on their relative rates. -/
theorem moving_riemann_packet {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {d : ι → ℝ} (mesh : Tendsto d l (𝓝 0)) (pos : ∀ᶠ i in l,0<d i)
    {p : ι → OSFourSpace} (soft : Tendsto p l (𝓝 0))
    (f : OSFourSpace → OSFourSpace → ℝ) (hf : Continuous (Function.uncurry f))
    {C : ℝ} (hC : 0≤C) (bd : ∀ q x, ‖q‖≤1 → ‖f q x‖≤C*normalPacketWeight x) :
    Tendsto (fun i => (d i)^4 * ∑' k,f (p i) (boxMomentum (d i) k)) l (𝓝 (∫ x,f 0 x)) := by
  let b := unitGrid
  obtain ⟨R,_,hr⟩ := sample_displacement b
  have lim : Tendsto (fun i => d i*R) l (𝓝 0) := by simpa using mesh.mul_const R
  have pn : ∀ᶠ i in l, ‖p i‖<1 := soft.norm.eventually_lt_const (by simp)
  have ev : ∀ᶠ i in l,0<d i ∧ d i*R<1 ∧ ‖p i‖≤1 := by
    filter_upwards [pos,lim.eventually_lt_const zero_lt_one,pn] with i hd h hp using ⟨hd,h,hp.le⟩
  let M := fun x => (C*2^6)*normalPacketWeight x
  have major i (hi : 0<d i ∧ d i*R<1 ∧ ‖p i‖≤1) x : ‖f (p i) (sample b (d i) x)‖≤M x :=
    (bd _ _ hi.2.2).trans ((mul_le_mul_of_nonneg_left (sample_packet ((hr _ hi.1 x).trans hi.2.1.le)) hC).trans_eq (by dsimp [M]; ring))
  have meas i := (hf.measurable.comp ((measurable_const (a:=p i)).prodMk (sample_measurable b (d i)))).aestronglyMeasurable (μ:=volume)
  have H : Tendsto (fun i => ∫ x,f (p i) (sample b (d i) x)) l (𝓝 (∫ x,f 0 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence M (Eventually.of_forall meas)
      (ev.mono (fun i hi => ae_of_all _ (major i hi))) (normal_packet_weight_integrable.const_mul _)
    apply ae_of_all
    intro x
    apply (hf.continuousAt (x:=(0,x))).tendsto.comp (f:=fun i => (p i,sample b (d i) x))
    apply soft.prodMk_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (pos.mono fun i hi => hr _ hi x) lim
  apply H.congr'
  filter_upwards [ev] with i hi
  have integ := (normal_packet_weight_integrable.const_mul (C*2^6)).mono' (meas i) (ae_of_all _ (major i hi))
  rw [cell_integral b hi.1 (f (p i)) integ,show volume.real (ZSpan.fundamentalDomain b)=1 from unit_volume,mul_one]
  congr 1
  exact ((Equiv.ofBijective gridMode grid_bijection).tsum_eq (fun k => f (p i) (d i • (k:OSFourSpace)))).symm

private theorem riemann_packet (f : OSFourSpace → ℝ) (hf : Continuous f) {C : ℝ} (hC : 0≤C)
    (bd : ∀ x,‖f x‖≤C*normalPacketWeight x) :
    Tendsto (fun d : ℝ => d^4 * ∑' k,f (boxMomentum d k)) (𝓝[>] (0:ℝ)) (𝓝 (∫ x,f x)) := by
  exact moving_riemann_packet (tendsto_id.mono_left nhdsWithin_le_nhds)
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ))) (p:=fun _ => 0) tendsto_const_nhds
    (fun _ => f) (hf.comp continuous_snd) hC (fun _ x _ => bd x)

private theorem kinetic_packet {σ : ℝ} (hs : σ∈Ioc (0:ℝ) 1) (s : OSFourSpace) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : OSFourSpace, ‖kinetic σ (q+s)‖≤C*normalPacketWeight q := by
  let K : ℝ := 2^6*(Finset.Iic (6,0)).sup (fun z : ℕ×ℕ => SchwartzMap.seminorm ℝ z.1 z.2) unitKinetic
  have win x : (1+‖x‖)^6*‖unitKinetic x‖≤K := by
    simpa only [K,norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ)
      (m:=(6,0)) (le_refl 6) (le_refl 0) unitKinetic x
  have hK : 0≤K := (by positivity : 0≤(1+‖(0:OSFourSpace)‖)^6*‖unitKinetic 0‖).trans (win 0)
  refine ⟨(1+‖s‖)^6*K/σ^7,by have := hs.1; positivity,?_⟩
  intro q
  let z := σ • (q+s)
  have tr := norm_sub_le (q+s) s
  rw [add_sub_cancel_right] at tr
  have rat : σ*(1+‖q‖)≤(1+‖s‖)*(1+‖z‖) := by
    rw [show ‖z‖=σ*‖q+s‖ by simp only [z,norm_smul,Real.norm_of_nonneg hs.1.le]]
    nlinarith only [hs.2,mul_le_mul_of_nonneg_left tr hs.1.le,mul_le_of_le_one_left (norm_nonneg s) hs.2,
      mul_nonneg (norm_nonneg s) (mul_nonneg hs.1.le (norm_nonneg (q+s)))]
  have power := pow_le_pow_left₀ (mul_nonneg hs.1.le (by positivity)) rat 6
  rw [mul_pow,mul_pow] at power
  rw [kinetic_scaled hs.1,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs.1).le,
    normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (pow_pos hs.1 7)]
  calc
    _ = (σ^6*(1+‖q‖)^6)*‖unitKinetic z‖ := by dsimp only [z]; field_simp [hs.1.ne']
    _ ≤ ((1+‖s‖)^6*(1+‖z‖)^6)*‖unitKinetic z‖ := mul_le_mul_of_nonneg_right power (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (win z) (by positivity)

private theorem density_packet {m σ : ℝ} (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (e t : ℝ) (u : ConeUnitDirection) :
    ∃ C : ℝ, 0≤C ∧ ∀ q, ‖constantFieldDensity e m σ (heatSectorCoordinates.symm q) u t‖≤C*normalPacketWeight q := by
  let s := (e*t) • heatSectorCoordinates u.val
  obtain ⟨U,hU,bd⟩ := kinetic_packet hs s
  obtain ⟨V,hV,bd0⟩ := kinetic_packet hs 0
  refine ⟨(2/m)*(U+V),by positivity,?_⟩
  intro q
  let p := heatSectorCoordinates.symm q
  let w := p+(e*t) • u.val
  apply (soft_log_difference hm (p+softChord σ w-softChord σ p) p).trans
  rw [show p+softChord σ w-softChord σ p-p=softChord σ w-softChord σ p by abel,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he z : ‖softChord σ z‖=‖kinetic σ (heatSectorCoordinates z)‖ := by
    rw [←chord_symbol,compressed_clifford_norm,heatSectorCoordinates.norm_map]
  apply (norm_sub_le ..).trans
  simp only [he,w,p,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply,add_mul]
  exact add_le_add (bd q) (by simpa only [add_zero] using bd0 q)

local instance : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

/-- The log of the full ordinary constant-field determinant, per physical
volume (2π/d)⁴, converges to the continuum density with measure d⁴p/(2π)⁴
as the reciprocal spacing decreases to zero. -/
theorem relative_chord_constant_volume_limit {m σ : ℝ} (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (e t : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun d : ℝ => (∑' k, constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t)/(2*π/d)^4)
      (𝓝[>] 0) (𝓝 ((∫ p : EuclideanPlaneMomentum,constantFieldDensity e m σ p u t)/(2*π)^4)) := by
  let f := fun q => constantFieldDensity e m σ (heatSectorCoordinates.symm q) u t
  have hlog : Continuous (softLog m) := continuous_iff_continuousAt.mpr fun x =>
    (soft_log_hasFDerivAt m x (by positivity)).continuousAt
  have ch : Continuous (softChord σ) := continuous_iff_continuousAt.mpr fun x => (soft_chord_hasFDerivAt σ x).continuousAt
  have hc : Continuous f := by unfold f constantFieldDensity; fun_prop
  obtain ⟨C,hC,bd⟩ := density_packet hm hs e t u
  have h := (riemann_packet f hc hC bd).div_const ((2*π)^4)
  have chart := heatSectorCoordinates.measurePreserving.integral_comp heatSectorCoordinates.toHomeomorph.measurableEmbedding f
  simp only [f,LinearIsometryEquiv.symm_apply_apply] at chart
  rw [←chart] at h
  exact h.congr' (by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with d hd
    dsimp only [f]
    rw [div_pow,div_div_eq_mul_div]; ring)

end UV.RelativeSoft
