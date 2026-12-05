import UV.ProcaPlaneTensor
import UV.ContinueHeatMaxwellPolar

/-! The exact angular coefficient of the *combined* Proca contact and
bubble. Radius and solid angle use Haar volume on the same Euclidean plane.
An orthonormal change of integration coordinates aligns an arbitrary transfer. -/
noncomputable section
namespace UV.ProcaPlane
open UV.SectorPlane UV.HeatMaxwell MeasureTheory Set Metric Filter Real
open scoped RealInnerProductSpace Topology

abbrev Angular := HeatUnitSphere
def axis : ScalarMomentum := EuclideanSpace.single 1 1

private theorem axis_unit : ‖axis‖=1 := by simp [axis,EuclideanSpace.norm_single]

theorem aligned_chart {p : Momentum} (hp : p≠0) :
    ∃ A : ScalarMomentum ≃ₗᵢ[ℝ] Momentum, A (‖p‖ • axis)=p := by
  let d := ‖p‖⁻¹ • heatSectorCoordinates p
  have hn : ‖d‖=1 := by
    simp only [d,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,heatSectorCoordinates.norm_map]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
  let U := (ℝ ∙ (axis-d))ᗮ.reflection
  have hu : U axis=d := Submodule.reflection_sub (axis_unit.trans hn.symm)
  refine ⟨U.trans heatSectorCoordinates.symm,?_⟩
  change heatSectorCoordinates.symm (U (‖p‖ • axis))=p
  rw [map_smul,hu,show ‖p‖ • d=heatSectorCoordinates p by simp [d,smul_smul,norm_ne_zero_iff.mpr hp]]
  exact heatSectorCoordinates.symm_apply_apply _

def traceCost (s r : ℝ) (q p : Momentum) :=
  LinearMap.trace ℝ Momentum (proca s q * (proca r q-proca r (q+p)))

private def scaledCost (s r P z : ℝ) (n : Angular) :=
  let c := P*(n.val 1)
  let a := 1+s*z^2
  let b := 1+r*z^2
  let d := 1+2*z*c+z^2*(P^2+r)
  3*z^2/a*(b⁻¹-d⁻¹)+(P^2-c^2)/(s*r*a*d)

private theorem last_den_pos {r : ℝ} (hr : 0<r) (P z : ℝ) (n : Angular) :
    0<1+2*z*(P*n.val 1)+z^2*(P^2+r) := by
  by_cases hz : z=0
  · simp [hz]
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have h := sq_nonneg ‖n.val+(z*P) • axis‖
  rw [norm_add_sq_real,hn,norm_smul,axis_unit,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,axis,EuclideanSpace.inner_single_right] at h
  simp at h
  nlinarith only [h,mul_pos (sq_pos_of_ne_zero hz) hr]

private theorem scaled_continuous {s r : ℝ} (hs : 0<s) (hr : 0<r) (P : ℝ) :
    Continuous (scaledCost s r P).uncurry := by
  have coord : Continuous (fun x : ℝ × Angular => x.2.val 1) :=
    (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp continuous_snd)
  let a := fun x : ℝ × Angular => 1+s*x.1^2
  let b := fun x : ℝ × Angular => 1+r*x.1^2
  let c := fun x : ℝ × Angular => P*x.2.val 1
  let d := fun x : ℝ × Angular => 1+2*x.1*c x+x.1^2*(P^2+r)
  have ca : Continuous a := by dsimp [a]; fun_prop
  have cb : Continuous b := by dsimp [b]; fun_prop
  have cc : Continuous c := continuous_const.mul coord
  have cd : Continuous d := by dsimp only [d]; fun_prop
  have na (x : ℝ × Angular) : a x≠0 := by dsimp [a]; positivity
  have nb (x : ℝ × Angular) : b x≠0 := by dsimp [b]; positivity
  have nd (x : ℝ × Angular) : d x≠0 := (last_den_pos hr P _ _).ne'
  exact (((continuous_const.mul (continuous_fst.pow 2)).div ca na).mul
    ((cb.inv₀ nb).sub (cd.inv₀ nd))).add
    ((continuous_const.sub (cc.pow 2)).div ((continuous_const.mul ca).mul cd)
      fun x => mul_ne_zero (mul_ne_zero (mul_ne_zero hs.ne' hr.ne') (na x)) (nd x))

private theorem scaled_trace {s r : ℝ} (hs : 0<s) (hr : 0<r)
    (A : ScalarMomentum ≃ₗᵢ[ℝ] Momentum) (P : ℝ) (n : Angular) {t : ℝ} (ht : 0<t) :
    t^2 * traceCost s r (A (t • n.val)) (A (P • axis))=scaledCost s r P t⁻¹ n := by
  rw [traceCost,proca_cost hs hr]
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have nx : ‖A (t • n.val)‖^2=t^2 := by simp [norm_smul,hn,abs_of_pos ht]
  have np : ‖A (P • axis)‖^2=P^2 := by simp [norm_smul,axis_unit]
  have cp : ⟪A (t • n.val),A (P • axis)⟫=t*(P*n.val 1) := by
    rw [A.inner_map_map,real_inner_smul_left,real_inner_smul_right,axis,EuclideanSpace.inner_single_right]
    simp
  have ny : ‖A (t • n.val)+A (P • axis)‖^2=t^2+2*t*(P*n.val 1)+P^2 := by
    rw [norm_add_sq_real,nx,np,cp]; ring
  simp only [nx,np,ny,cp,scaledCost]
  have dh := last_den_pos hr P t⁻¹ n
  have dr : 0<t^2+2*t*(P*n.val 1)+P^2+r := by rw [←ny]; positivity
  have eq : 1+2*t⁻¹*(P*n.val 1)+t⁻¹^2*(P^2+r)=
      (t^2+2*t*(P*n.val 1)+P^2+r)/t^2 := by field_simp; ring
  have es (v : ℝ) : 1+v*t⁻¹^2=(t^2+v)/t^2 := by field_simp
  rw [eq,es,es]
  field_simp

private theorem limit_angular (s r P : ℝ) :
    (∫ n : Angular, scaledCost s r P 0 n ∂(volume : Measure ScalarMomentum).toSphere)=
      3*π^2*P^2/(2*(s*r)) := by
  let μ := (volume : Measure ScalarMomentum).toSphere
  have mass : (∫ _ : Angular,(1:ℝ) ∂μ)=2*π^2 := by
    simpa only [heatSphereMoment,pow_zero,mul_one] using heatSphereMoment_zero
  have second : (∫ n : Angular,n.val 1^2 ∂μ)=π^2/2 := by
    simpa only [heatSphereMoment,pow_zero,mul_one] using heatSphereMoment_left
  have coord : Continuous (fun n : Angular => n.val 1^2) :=
    ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).pow 2
  have hi : Integrable (fun n : Angular => n.val 1^2) μ := coord.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc _ = ∫ n : Angular,(P^2/(s*r))*(1-n.val 1^2) ∂μ := by
         apply integral_congr_ae; exact ae_of_all _ fun n => by simp [scaledCost]; ring
       _ = _ := by rw [integral_const_mul,integral_sub (integrable_const _) hi,mass,second]; ring

/-- Radial density per dX for one real component including the 1/4
coefficient and the loop normalization d⁴q/(2π)⁴, with X=t². -/
def radialDensity (s r : ℝ) (A : ScalarMomentum ≃ₗᵢ[ℝ] Momentum) (p : Momentum) (t : ℝ) :=
  (1/(8*(2*π)^4))*∫ n : Angular, t^2*traceCost s r (A (t • n.val)) p
    ∂(volume : Measure ScalarMomentum).toSphere

theorem radial_leading {s r : ℝ} (hs : 0<s) (hr : 0<r) (p : Momentum) (hp : p≠0) :
    ∃ A : ScalarMomentum ≃ₗᵢ[ℝ] Momentum, A (‖p‖ • axis)=p ∧
      Tendsto (radialDensity s r A p) atTop (𝓝 (3*‖p‖^2/(256*π^2*s*r))) := by
  obtain ⟨A,ha⟩ := aligned_chart hp
  refine ⟨A,ha,?_⟩
  let μ := (volume : Measure ScalarMomentum).toSphere
  have cont : Continuous (fun z : ℝ => ∫ n : Angular,scaledCost s r ‖p‖ z n ∂μ) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=μ) (scaled_continuous hs hr ‖p‖)
        (s:=(univ:Set Angular)) isCompact_univ)
  have lim := ((cont.tendsto 0).comp (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ => t⁻¹) atTop (𝓝 0))).const_mul (1/(8*(2*π)^4))
  rw [limit_angular] at lim
  have coeff : 1/(8*(2*π)^4)*(3*π^2*‖p‖^2/(2*(s*r)))=3*‖p‖^2/(256*π^2*s*r) := by field_simp; ring
  rw [coeff] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (1/(8*(2*π)^4))*(∫ n : Angular,scaledCost s r ‖p‖ t⁻¹ n ∂μ)=_
  unfold radialDensity
  apply congrArg ((1/(8*(2*π)^4)) * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun n => by simpa only [ha] using (scaled_trace hs hr A ‖p‖ n ht).symm

private theorem polar_mean_integrable {f : ScalarMomentum → ℝ} (hf : Integrable f) :
    IntegrableOn (fun t : ℝ => t^3*(∫ n : Angular, f (t • n.val)
      ∂(volume : Measure ScalarMomentum).toSphere)) (Ioi 0) := by
  let μ : Measure ScalarMomentum := volume
  let e := (homeomorphUnitSphereProd ScalarMomentum).toMeasurableEquiv
  have chart : MeasurePreserving e (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow 3)) := by
    simpa only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub] using μ.measurePreserving_homeomorphUnitSphereProd
  have punctured : Integrable (fun q : ({(0:ScalarMomentum)}ᶜ:Set ScalarMomentum) => f q.val) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hp := ((MeasurePreserving.symm e chart).integrable_comp_emb e.symm.measurableEmbedding).mpr punctured
  have prod : Integrable (fun x : Angular × Ioi (0:ℝ) => f (x.2.val • x.1.val))
      (μ.toSphere.prod (Measure.volumeIoiPow 3)) := by
    simpa only [Function.comp_def,homeomorphUnitSphereProd_symm_apply_coe] using hp
  have radial := prod.integral_prod_right
  rw [Measure.volumeIoiPow,integrable_withDensity_iff_integrable_smul'] at radial
  · apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
    convert radial using 1
    funext t
    simp [ENNReal.toReal_ofReal (pow_nonneg t.property.le 3),smul_eq_mul,μ]
  · fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

local instance sectorMeasurable : MeasurableSpace Momentum := borel _
local instance sectorBorel : BorelSpace Momentum := ⟨rfl⟩

/-- Absolute integrability fails for the full four-dimensional word with its
zero-transfer contact included. A constant rotation cancels pointwise. -/
theorem contact_divergence {s r : ℝ} (hs : 0<s) (hr : 0<r) (p : Momentum) (hp : p≠0) :
    (¬Integrable (fun q : Momentum => traceCost s r q p)) ∧
    (∀ q : Momentum, traceCost s r q 0=0) := by
  refine ⟨?_,fun q => by simp [traceCost]⟩
  intro hi
  obtain ⟨A,_,lim⟩ := radial_leading hs hr p hp
  let c := 3*‖p‖^2/(256*π^2*s*r)
  have cp : 0<c := by dsimp [c]; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp (lim.eventually (lt_mem_nhds (show c/2<c by linarith)))
  have chart := (A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).mpr hi
  have hpol := (polar_mean_integrable chart).const_mul (1/(8*(2*π)^4))
  have ht := IntegrableOn.mono_set hpol (Ioi_subset_Ioi (show 0≤max 1 R from zero_le_one.trans (le_max_left ..)))
  have bad : IntegrableOn (fun _ : ℝ => c/2) (Ioi (max 1 R)) := by
    apply ht.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hx
    have t1 := (le_max_left 1 R).trans hx.le
    have pos : 0≤radialDensity s r A p t := (half_pos cp).le.trans (hR t ((le_max_right 1 R).trans hx.le)).le
    rw [Real.norm_of_nonneg (half_pos cp).le]
    calc c/2 ≤ radialDensity s r A p t := (hR t ((le_max_right 1 R).trans hx.le)).le
         _ ≤ t*radialDensity s r A p t := le_mul_of_one_le_left pos t1
         _ = _ := by
           rw [radialDensity,integral_const_mul]
           simp only [Function.comp_apply]
           ring
  simp [integrableOn_const_iff,Real.volume_Ioi,(half_pos cp).ne'] at bad

end UV.ProcaPlane
