import UV.PhotonSewingResponse
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Finite coupling in the normalized photon units. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.PhotonSewing
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {δ g : ℝ}

def pencil (g : ℝ) (B : H →L[ℂ] H) := (1:H →L[ℂ] H)+(g:ℂ) • B

theorem inverse_gap (D : H →L[ℂ] H) (hd : 0<δ)
    (h : ∀ x, δ*‖x‖^2 ≤ (inner ℂ (D x) x).re) :
    IsUnit D ∧ ∀ x, ‖Ring.inverse D x‖ ≤ δ⁻¹*‖x‖ := by
  have hb (x : H) : ‖x‖^2 * δ ≤ ‖inner ℂ (D x) x‖ := by
    rw [mul_comm]
    exact (h x).trans (Complex.re_le_norm _)
  have hu := isUnit_of_forall_le_norm_inner_map D (c:=⟨δ,hd.le⟩) hd hb
  refine ⟨hu, fun x => ?_⟩
  let y := Ring.inverse D x
  have he : D y=x := DFunLike.congr_fun (Ring.mul_inverse_cancel D hu) x
  change ‖y‖≤_
  by_cases hz : y=0
  · rw [hz,norm_zero]
    positivity
  have hq := (hb y).trans (norm_inner_le_norm _ _)
  rw [he] at hq
  rw [←div_eq_inv_mul,le_div_iff₀ hd]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
  nlinarith

theorem finite_point (basis : HilbertBasis ι ℂ H) (w : H) (B : H →L[ℂ] H)
    (hg : 0<g) (hd : 0<δ)
    (hs : Summable fun i => ‖B (basis i)‖^2)
    (h : ∀ x,δ*‖x‖^2≤(inner ℂ (pencil g B x) x).re) :
    ‖(‖w‖^2:ℂ) - inner ℂ w (Ring.inverse (pencil g B) w)‖ ≤
       g*δ⁻¹*(‖w‖^2 * Real.sqrt (hsSquare basis B)) := by
  obtain ⟨hu,hr⟩ := inverse_gap _ hd h
  let R := Ring.inverse (pencil g B)
  have hi : R * (1+(g:ℂ) • B) = 1 := Ring.inverse_mul_cancel _ hu
  have hv : w - R w = (g:ℂ) • R (B w) := by
    have ho := DFunLike.congr_fun hi w
    simp only [mul_apply, add_apply, one_apply, smul_apply,map_add,map_smul] at ho
    exact sub_eq_iff_eq_add'.mpr ho.symm
  have hw : inner ℂ w w=(‖w‖^2:ℂ) := inner_self_eq_norm_sq_to_K w
  rw [←hw,← inner_sub_right,show w-Ring.inverse (pencil g B) w=_ from hv,inner_smul_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hg.le]
  have hb := (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right (opNorm_le_hs basis _ hs) (norm_nonneg _))
  calc
    _ ≤ g*(‖w‖*(δ⁻¹*(Real.sqrt (hsSquare basis B)*‖w‖))) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hr _).trans
          (mul_le_mul_of_nonneg_left hb (by positivity))) (norm_nonneg _))) hg.le
    _ = _ := by ring

open private l2_pair from UV.PhotonSewingResponse

theorem finite_ring [IsProbabilityMeasure μ]
    (basis : HilbertBasis ι ℂ H) (w : Ω→H) (B : Ω→H →L[ℂ] H)
    (hg : 0<g) (hd : 0<δ)
    (hgap : ∀ᵐ ξ ∂μ,∀ x,δ*‖x‖^2≤(inner ℂ (pencil g (B ξ) x) x).re)
    (hs : ∀ᵐ ξ ∂μ,Summable fun i => ‖B ξ (basis i)‖^2)
    (hfour : MemLp (fun ξ => ‖w ξ‖^2) 2 μ)
    (hring : MemLp (fun ξ => Real.sqrt (hsSquare basis (B ξ))) 2 μ)
    (hmeas : AEStronglyMeasurable (fun ξ => inner ℂ (w ξ)
      (Ring.inverse (pencil g (B ξ)) (w ξ))) μ) :
    let resp := fun ξ => inner ℂ (w ξ) (Ring.inverse (pencil g (B ξ)) (w ξ))
    Integrable resp μ ∧
    ‖((∫ ξ,‖w ξ‖^2 ∂μ : ℝ):ℂ) - (∫ ξ,resp ξ ∂μ)‖^2 ≤
      g^2*δ⁻¹^2*(∫ ξ,‖w ξ‖^4 ∂μ)*(∫ ξ,hsSquare basis (B ξ) ∂μ) := by
  intro resp
  let f := fun ξ => ‖w ξ‖^2
  let v := fun ξ => Real.sqrt (hsSquare basis (B ξ))
  let L := fun ξ => (f ξ:ℂ) - resp ξ
  let k := g*δ⁻¹
  have hk : 0≤k := by unfold k; positivity
  have hi : Integrable (fun ξ => k*(f ξ*v ξ)) μ :=
    (hfour.integrable_mul hring).const_mul _
  have major : ∀ᵐ ξ ∂μ, ‖L ξ‖≤k*(f ξ*v ξ) := by
    filter_upwards [hs,hgap] with ξ h₁ h₂
    simpa [L,resp,k,f,v] using finite_point basis (w ξ) (B ξ) hg hd h₁ h₂
  have hf : Integrable (fun ξ => (f ξ:ℂ)) μ :=
    (hfour.integrable (by norm_num)).ofReal
  have hl : Integrable L μ := hi.mono' (hf.aestronglyMeasurable.sub hmeas) major
  have hr : Integrable resp μ := (hf.sub hl).congr (Eventually.of_forall fun ξ => by simp [L])
  refine ⟨hr,?_⟩
  have normf : ‖hfour.toLp f‖^2=∫ ξ,‖w ξ‖^4 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,l2_pair hfour hfour]
    apply integral_congr_ae; exact ae_of_all _ fun _ => by ring
  have normv : ‖hring.toLp v‖^2=∫ ξ,hsSquare basis (B ξ) ∂μ := by
    rw [←real_inner_self_eq_norm_sq,l2_pair hring hring]
    exact integral_congr_ae (ae_of_all _ fun ξ => Real.mul_self_sqrt (tsum_nonneg fun _ => sq_nonneg _))
  have cs := real_inner_le_norm (hfour.toLp f) (hring.toLp v)
  rw [l2_pair hfour hring] at cs
  have bound := norm_integral_le_of_norm_le hi major
  unfold L at bound
  rw [integral_const_mul,integral_sub hf hr,integral_complex_ofReal] at bound
  have r := pow_le_pow_left₀ (norm_nonneg _) (bound.trans (mul_le_mul_of_nonneg_left cs hk)) 2
  rw [mul_pow,mul_pow,mul_pow,normf,normv] at r
  simpa only [mul_assoc] using r

end UV.PhotonSewing
