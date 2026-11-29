import UV.HeatLinkRadialTail
import UV.HeatLinkWilsonPhaseCost

/-! Deterministic majorant for the charged real-background determinant,
including the matched power and matched coefficient endpoint. -/

noncomputable section
open MeasureTheory Real Set Filter UV.HeatLinkGround
open scoped Topology
namespace UV.HeatLinkDeterminant

def backgroundCap (α B C c r : ℝ) := B*r^(-(3*α))*(1+C*exp (-c*r^(-α)))

theorem cap_matches_width {r α m V C c : ℝ} (hr : 0<r) :
    let σ := sqrt (r^α)
    V/(2*m^2)*(UV.HeatLinkMarks.liftDiagonal σ*(1+C*exp (-c/σ^2))) =
      backgroundCap α (V/(32*π^2*m^2)) C c r := by
  intro σ
  have hs : σ^2=r^α := sq_sqrt (rpow_pos_of_pos hr α).le
  have h6 : σ^6=(r^α)^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,hs]
  have hpow : r^(3*α)=(r^α)^3 := by rw [mul_comm]; exact rpow_mul_natCast hr.le α 3
  rw [UV.HeatLinkMarks.liftDiagonal,backgroundCap,hs,h6,rpow_neg hr.le,hpow,rpow_neg hr.le]
  ring

private theorem cap_near_tip {p A α B C c : ℝ} (hA : 0<A) (hB : 0≤B)
    (hC : 0≤C) (hc : 0<c) (h : 3*α<p ∨ (p=3*α ∧ B≤A)) :
    ∃ K : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), backgroundCap α B C c r - A*r^(-p) ≤ K := by
  have hlead : ∀ᶠ r in 𝓝[>] (0:ℝ), B*r^(-(3*α)) ≤ A*r^(-p) := by
    rcases h with h | ⟨rfl,h⟩
    · have hs := sub_pos.mpr h
      have h₀ : Tendsto (fun r : ℝ => r^(p-3*α)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_rpow hs.ne'] using (continuous_rpow_const hs.le).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
      have H := (h₀.const_mul B).eventually_le_const (show B*0<A by simpa)
      filter_upwards [H,self_mem_nhdsWithin] with r h (hr : r∈Ioi 0)
      have eq : r^(p-3*α)*r^(-p)=r^(-(3*α)) := by rw [←rpow_add hr]; congr 1; ring
      rw [←eq,←mul_assoc]; exact mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hr _).le
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r∈Ioi 0)
      exact mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hr _).le
  refine ⟨B*C*((3:ℕ).factorial/c^3),?_⟩
  filter_upwards [hlead,self_mem_nhdsWithin] with r hl (hr : r∈Ioi 0)
  have hscale : r^(-(3*α))=(r^(-α))^3 := by
    rw [show -(3*α)=(-α)*(3:ℕ) by push_cast; ring]
    exact rpow_mul_natCast hr.le _ _
  have he := pow_mul_exp_neg_le hc (rpow_pos_of_pos hr (-α)).le 3
  unfold backgroundCap
  rw [neg_mul c]
  rw [←hscale] at he
  nlinarith only [hl,mul_le_mul_of_nonneg_left he (mul_nonneg hB hC)]

theorem background_radial_cap {d q E α B C c : ℝ} (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hB : 0≤B) (hC : 0≤C) (hc : 0<c)
    (h : 3*α<d-1 ∨ (d-1=3*α ∧ B≤2*q/(d-1))) :
    let F := fun r => u r^2*exp (backgroundCap α B C c r)
    ∃ K : ℝ, 0<K ∧ (∀ r∈Ioc (0:ℝ) 1, F r≤K*r^d) ∧ IntegrableOn F (Ioc 0 1) := by
  intro F
  let p := d-1
  let A := 2*q/p
  have hA : 0<A := div_pos (by positivity) (sub_pos.mpr hd)
  obtain ⟨_,D,_,hD,hupp⟩ := angular_ground_density hd hq u g huc hz hp hu hg
  obtain ⟨L,hL⟩ := cap_near_tip hA hB hC hc h
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), F r≤(D*exp L)*r^d := by
    filter_upwards [hupp,hL,self_mem_nhdsWithin] with r hU hcap (hr : r∈Ioi 0)
    apply (mul_le_mul_of_nonneg_right hU.2 (exp_pos _).le).trans
    rw [show D*(r^d*exp (-(2*q/(d-1))*r^(-(d-1))))*exp (backgroundCap α B C c r)=
        (D*r^d)*exp (backgroundCap α B C c r - A*r^(-p)) by
          rw [show -(2*q/(d-1))*r^(-(d-1)) = -(A*r^(-p)) by dsimp [A,p]; ring,exp_sub,exp_neg,div_eq_mul_inv]; ring]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hcap) (mul_nonneg hD.le (rpow_pos_of_pos hr _).le)).trans_eq (by ring)
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let s := min δ 1
  have hs : 0<s := lt_min hδ zero_lt_one
  have hs₁ : s≤1 := min_le_right ..
  have hFcont : ContinuousOn F (Ioc 0 1) := by
    apply ((huc.mono Ioc_subset_Icc_self).pow 2).mul
    apply Real.continuous_exp.comp_continuousOn
    intro x hx
    unfold backgroundCap
    apply ContinuousAt.continuousWithinAt
    have hx' : x≠0 := hx.1.ne'
    fun_prop (disch := first | exact hx' | positivity)
  have hsub : Icc s (1:ℝ) ⊆ Ioc 0 1 := fun x hx => ⟨hs.trans_le hx.1,hx.2⟩
  have hratio : ContinuousOn (fun r => F r/r^d) (Icc s 1) := (hFcont.mono hsub).div
    ((continuous_rpow_const (zero_lt_one.trans hd).le).continuousOn)
    (fun r hr => (rpow_pos_of_pos (hs.trans_le hr.1) _).ne')
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs₁) hratio
  let K := max (D*exp L) (F x/x^d)
  have hK : 0<K := (mul_pos hD (exp_pos _)).trans_le (le_max_left ..)
  have hpt (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : F r ≤ K*r^d := by
    by_cases hr' : r≤s
    · exact (H ⟨hr.1,hr'.trans (min_le_left ..)⟩).trans (mul_le_mul_of_nonneg_right
        (le_max_left ..) (rpow_pos_of_pos hr.1 _).le)
    · apply (div_le_iff₀ (rpow_pos_of_pos hr.1 d)).mp
      exact (hmax (show r∈Icc s 1 from ⟨(lt_of_not_ge hr').le,hr.2⟩)).trans (le_max_right ..)
  refine ⟨K,hK,hpt,?_⟩
  apply ((continuous_const.mul (continuous_rpow_const (zero_lt_one.trans hd).le)).integrableOn_Icc
    (a := (0:ℝ)) (b := 1) (μ := volume)).mono_set Ioc_subset_Icc_self |>.mono'
    (hFcont.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le : 0≤F r)]
  exact hpt r hr

end UV.HeatLinkDeterminant
