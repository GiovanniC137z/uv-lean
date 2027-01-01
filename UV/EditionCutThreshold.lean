import UV.EditionCutSpin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration of the rectangular reference law, with no differentiation
at the moving threshold. The input is the on-shell weighted cut formula,
after common external factors have been removed. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass PauliCut
open scoped Topology
variable {n : ℕ} (b : Axes n) {L m a : ℝ}

theorem sqrt_area : (∫ s : ℝ in 0..1, √(1-s)) = 2/3 := by
  rw [intervalIntegral.integral_comp_sub_left Real.sqrt 1, sub_self, sub_zero]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2)), Real.one_rpow,
    Real.zero_rpow (by norm_num)]
  norm_num

def correction (L m a : ℝ) (D : ℝ → ℝ) (δ : ℝ) :=
  ∫ v in a..a+δ, D v * rho b L m (a+δ) v

/-- D need only be continuous on the side of the newly open cut.
Clamping is confined to the continuity proof and never changes
the integrand on the physical integration interval. -/
theorem correction_limit (hm : 0<m) (ha : 0≤a) {D : ℝ → ℝ} (hd : ContinuousOn D (Ici a)) :
    Tendsto (fun δ => correction b L m a D δ/(δ*√δ)) (𝓝[>] 0)
      (𝓝 (D a * rest b L m a * (2/3))) := by
  let z (δ s : ℝ) := (max a (a+δ),max a (δ*s+a))
  let F (δ s : ℝ) := D (z δ s).2 * scale b L m (z δ s) * √(1-s)
  have hz : Continuous (Function.uncurry z) := by unfold Function.uncurry z; fun_prop
  have hD : Continuous (fun x : ℝ × ℝ => D (z x.1 x.2).2) :=
    hd.comp_continuous hz.snd (fun x => le_max_left a (x.1*x.2+a))
  have hs : Continuous (fun x : ℝ × ℝ => scale b L m (z x.1 x.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (prefactor_cont b hm (ha.trans (le_max_left a (a+x.1)))
      (ha.trans (le_max_left a (x.1*x.2+a)))).comp (f := Function.uncurry z) (x := x) hz.continuousAt
  have hF : Continuous (fun δ => ∫ s in (0:ℝ)..1, F δ s) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hD.mul hs).mul (continuous_const.sub continuous_snd).sqrt
  have ht := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have he : (∫ s in (0:ℝ)..1, F 0 s) = D a * rest b L m a * (2/3) := by
    simp only [F,z,add_zero,zero_mul,zero_add,max_self,at_rest b hm ha,
      intervalIntegral.integral_const_mul,sqrt_area]
  rw [←he]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have es := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
    (fun v => D v * rho b L m (a+δ) v) δ a
  rw [smul_eq_mul,mul_zero,zero_add,mul_one,add_comm δ a] at es
  have de : δ*√δ ≠ 0 := by positivity
  dsimp only [correction]
  rw [←es,eq_div_iff de,mul_comm _ (δ*√δ),mul_assoc,←intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le zero_le_one] at hs'
  have hlo : a ≤ δ*s+a := le_add_of_nonneg_left (mul_nonneg hδ.le hs'.1)
  have hhi : δ*s+a ≤ a+δ := by linarith [mul_le_mul_of_nonneg_left hs'.2 hδ.le]
  simp only [F,z,max_eq_right hlo,max_eq_right (le_add_of_nonneg_right hδ.le)]
  rw [normalized b hm (ha.trans hlo) hhi,show a+δ-(δ*s+a)=δ*(1-s) by ring,sqrt_mul hδ.le]
  ring

theorem heavy_limit (hm : 0<m) (ha : 0<a) :
    let M := twNorm m a
    let hM := spinMark L M (b.slot 0) (b.slot 1)
    Tendsto (fun ε => correction b L m a (fun v => -2*a^2/v^3) ε / (ε * √ε))
      (𝓝[>] 0) (𝓝 (- (1+(m/M)*hM)^2 / (6*π^2*a*M))) := by
  have hd : ContinuousOn (fun v => -2*a^2/v^3) (Ici a) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => pow_ne_zero _ (ha.trans_le hx).ne')
  have ht := correction_limit b (L:=L) hm ha.le hd
  convert ht using 2
  unfold rest
  have hM : 0 < twNorm m a := by unfold twNorm; positivity
  field_simp
  ring

/-- Linear correction to the ratio, for the integrated rectangular law
and a shell derivative D. Nonvanishing of the denominator is deduced. -/
theorem ratio_limit (hm : 0<m) (hL : 0<L) {D : ℝ → ℝ} (hd : ContinuousOn D (Ici 0)) :
    Tendsto (fun U => ((rho b L m U 0 + correction b L m 0 D U)/rho b L m U 0-1)/U)
      (𝓝[>] 0) (𝓝 (2*D 0/3)) := by
  have ht := correction_limit b (L:=L) hm le_rfl hd
  have hp : 0 < rest b L m 0 := rest_pos b hm hL le_rfl
  have hs : Tendsto (fun U => scale b L m (U,0)) (𝓝[>] 0) (𝓝 (rest b L m 0)) := by
    rw [←at_rest b hm le_rfl]
    exact (prefactor_cont b hm le_rfl le_rfl).tendsto.comp
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim := ht.div hs hp.ne'
  rw [show D 0 * rest b L m 0 * (2/3)/rest b L m 0=2*D 0/3 by field_simp] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,hs.eventually (lt_mem_nhds hp)] with U hU hu
  simp only [Pi.div_apply]
  change 0<U at hU
  change 0<scale b L m (U,0) at hu
  rw [normalized b hm le_rfl hU.le,sub_zero]
  field_simp
  ring

theorem light_limit (hm : 0<m) (hL : 0<L) {D : ℝ → ℝ} (hd : ContinuousOn D (Ici 0))
    (moment : D 0= -(L^2)/((n:ℝ)+2)) :
    Tendsto (fun U => ((rho b L m U 0 + correction b L m 0 D U)/rho b L m U 0-1)/U)
      (𝓝[>] 0) (𝓝 (-2*L^2/(3*((n:ℝ)+2)))) := by
  convert ratio_limit b hm hL hd using 2
  rw [moment]
  field_simp

end UV.EditionCut
