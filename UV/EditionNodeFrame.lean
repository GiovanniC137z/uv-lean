import Mathlib.Tactic.Module
import UV.EditionNodeBoost
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! On-shell coordinates of the elastic transfer. The output direction is a
unit vector. The spatial momentum and the positive shell component remain
separate throughout. -/
noncomputable section
namespace UV.MassNode
open Real Set MeasureTheory UV.SectorPlane
open scoped ENNReal InnerProductSpace

def incident (m z : ℝ) (n : UnitVector Spatial) := (m*sinh z) • (n : Spatial)

theorem incident_coordinates {m : ℝ} (hm : 0<m) (z : ℝ) (hz : 0≤z) (n : UnitVector Spatial) :
    let p := incident m z n
    shellFrequency m p = m*cosh z ∧ cosh z=shellFrequency m p/m ∧
      tanh z=‖p‖/shellFrequency m p := by
  dsimp only
  have e : ‖incident m z n‖ = m*sinh z := by
    rw [incident,norm_smul,n.property,mul_one,Real.norm_of_nonneg (mul_nonneg hm.le
      (sinh_nonneg_iff.mpr hz))]
  have h : shellFrequency m (incident m z n) = m*cosh z := by
    unfold shellFrequency
    rw [e]
    apply (sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg hm.le (cosh_pos z).le)).mpr
    rw [mul_pow,mul_pow,cosh_sq']; ring
  rw [h,e,tanh_eq_sinh_div_cosh]
  refine ⟨rfl,?_,?_⟩ <;> field_simp

theorem realise {m : ℝ} (hm : 0<m) (p : Spatial) :
    ∃ z : ℝ, 0≤z ∧ ∃ n : UnitVector Spatial, incident m z n = p := by
  refine ⟨arsinh (‖p‖/m),arsinh_nonneg_iff.mpr (by positivity),?_⟩
  by_cases h : p=0
  · subst p
    exact ⟨⟨EuclideanSpace.single (0 : Fin 3) (1:ℝ),by simp⟩,by simp [incident]⟩
  have h0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr h
  let n : UnitVector Spatial :=
    ⟨‖p‖⁻¹ • p,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h0]⟩
  refine ⟨n,?_⟩
  rw [incident,sinh_arsinh,mul_div_cancel₀ _ hm.ne']
  exact smul_inv_smul₀ h0 p

theorem projected {m t : ℝ} (hm : 0<m) (ht : 0<t) (z : ℝ) (hz : 0≤z)
    (n w : UnitVector Spatial) :
    let p := incident m z n
    let p' := boost m z n ((m*a t) • (w:Spatial))
    let u := ⟪(n:Spatial),(w:Spatial)⟫_ℝ
    shellFrequency m p' = cosh z*m*(1+t+tanh z*a t*u) ∧
      ‖p-p'‖^2 = m^2*(2*t+cosh z^2*(t+tanh z*a t*u)^2) ∧
      t = (‖p-p'‖^2 - (shellFrequency m p - shellFrequency m p')^2)/(2*m^2) := by
  intro p p' u
  let x := m*a t*u
  let k := (m*a t) • (w:Spatial)
  let q := k - x • (n:Spatial)
  have hn : ⟪(n:Spatial),k⟫_ℝ=x := by unfold k; rw [real_inner_smul_right]
  have hq : ⟪(n:Spatial),q⟫_ℝ=0 := by
    unfold q
    rw [inner_sub_right,hn,real_inner_smul_right,real_inner_self_eq_norm_sq,n.property]; ring
  have hsum : x • (n:Spatial)+q=k := by unfold q; abel
  have hs : ‖q‖^2+x^2=(m*a t)^2 := by
    have h := congrArg (fun z : Spatial => ‖z‖^2) hsum
    dsimp only at h
    rw [norm_add_sq_real,norm_smul,n.property,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_left,hq] at h
    unfold k at h
    rw [norm_smul,w.property,mul_one,Real.norm_eq_abs,sq_abs] at h
    linarith
  let d := m^2 + ‖q‖^2
  let l := axialBoostCoordinate d z x
  have he : p'=l • (n:Spatial)+q := by
    change boost m z n k = _
    have ha : √(m^2+‖k‖^2) = axialFrequency d x := by
      unfold axialFrequency d
      rw [←hsum,norm_add_sq_real,norm_smul,n.property,mul_one,Real.norm_eq_abs,sq_abs,
        real_inner_smul_left,hq]; congr 1; ring
    rw [boost,ha,hn]
    unfold l axialBoostCoordinate
    rw [show k = x • (n:Spatial)+q from hsum.symm]
    module
  have hF : shellFrequency m p'=axialBoostFrequency d z x := by
    rw [he,←axialBoostFrequency_on_shell (show 0<d by unfold d; positivity)]
    unfold shellFrequency axialFrequency
    change √(‖l • (n:Spatial)+q‖^2+m^2)=√(d+l^2)
    rw [norm_add_sq_real,norm_smul,n.property,mul_one,Real.norm_eq_abs,sq_abs,
        real_inner_smul_left,hq]; unfold d; congr 1; ring
  have hr := recoil hm ht z u n q hq hs
  have h1 := hF.trans hr.1
  have h2 : ‖p-p'‖^2 = m^2*(2*t+cosh z^2*(t+tanh z*a t*u)^2) := by
    rw [norm_sub_rev,he]; exact hr.2
  refine ⟨h1,h2,?_⟩
  rw [h1,h2,show shellFrequency m p = _ from (incident_coordinates hm z hz n).1]
  field_simp
  ring

end UV.MassNode
