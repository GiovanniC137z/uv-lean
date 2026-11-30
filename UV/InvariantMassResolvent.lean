import UV.InvariantMassBorn

/-! The exact subthreshold inverse on the prepared channel space. Under
multiplication by the normalized channel wave function, the constant vector
represents that wave function and the rank-one interaction takes its mean. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
namespace UV.InvariantMass

def belowMultiplier (J : RestChart) (m ζ : ℝ) (x : Channels) := (massSq J m x-ζ)⁻¹
def compression (P : Measure Channels) (J : RestChart) (m ζ : ℝ) := ∫ x, belowMultiplier J m ζ x ∂P

theorem below_positive (J : RestChart) {m ζ : ℝ} (hm : 0<m) (hz : ζ<4*m^2) (x : Channels) :
    0<belowMultiplier J m ζ x := inv_pos.mpr (sub_pos.mpr (hz.trans_le (mass_gap J hm x)))

theorem compression_bounds (P : Measure Channels) [IsProbabilityMeasure P] (J : RestChart)
    {m ζ : ℝ} (hm : 0<m) (hz : ζ<4*m^2) :
    0<compression P J m ζ ∧ compression P J m ζ≤(4*m^2-ζ)⁻¹ := by
  let R := belowMultiplier J m ζ
  have h (x) : R x ≤ (4*m^2-ζ)⁻¹ := inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_right (mass_gap J hm x) ζ)
  have hi : Integrable R P := Integrable.of_bound ((mass_measurable J m).sub_const ζ).inv.aestronglyMeasurable _
    (ae_of_all _ fun x => (Real.norm_of_nonneg (below_positive J hm hz x).le).le.trans (h x))
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun x => (below_positive J hm hz x).le) hi).2
    rw [show Function.support R=univ from eq_univ_iff_forall.mpr (fun x => (below_positive J hm hz x).ne')]
    simp
  · simpa using integral_mono hi (integrable_const (μ := P) _) h

def rankSolution (P : Measure Channels) (J : RestChart) (m ζ coupling : ℝ) (f : Channels → ℂ) (x : Channels) :=
  let R := freeFactor J m ζ
  R x*f x - ((coupling:ℂ)*(∫ y, R y*f y ∂P)/(1+coupling*compression P J m ζ : ℝ))*R x

theorem massive_rank_inverse (P : Measure Channels) [IsProbabilityMeasure P] (J : RestChart)
    {m ζ coupling : ℝ} (hm : 0<m) (hz : ζ<4*m^2) (hcoupling : 0≤coupling) (f : Channels → ℂ) (hf : MemLp f 2 P) :
    let u := rankSolution P J m ζ coupling f
    MemLp u 2 P ∧ (∀ x, ((massSq J m x:ℂ)-ζ)*u x+(coupling:ℂ)*(∫ y,u y ∂P)=f x) ∧
      ∀ v : Channels → ℂ, MemLp v 2 P →
        (∀ᵐ x ∂P, ((massSq J m x:ℂ)-ζ)*v x+(coupling:ℂ)*(∫ y,v y ∂P)=f x) → v =ᵐ[P] u := by
  intro u
  let R := freeFactor J m ζ
  let B := compression P J m ζ
  let b : ℂ := ∫ y, R y*f y ∂P
  have hden : 0<1+coupling*B := by dsimp [B]; nlinarith only [mul_nonneg hcoupling (compression_bounds P J hm hz).1.le]
  have hd : (1+(coupling:ℂ)*(B:ℂ))≠0 := by exact_mod_cast hden.ne'
  have hd' (x : Channels) : ((massSq J m x:ℂ)-(ζ:ℂ))≠0 := by
    exact_mod_cast (sub_pos.mpr (hz.trans_le (mass_gap J hm x))).ne'
  have hR (x) : ((massSq J m x:ℂ)-ζ)*R x=1 := mul_inv_cancel₀ (hd' x)
  have hmem : MemLp R ⊤ P := MemLp.of_bound (factor_measurable J m _).aestronglyMeasurable _
    (ae_of_all _ (factor_subthreshold J hm hz))
  have hR2 : MemLp R 2 P := hmem.mono_exponent le_top
  have hRf : MemLp (fun x => R x*f x) 2 P := hf.mul' hmem
  have hRi := hR2.integrable one_le_two
  have hFi := hRf.integrable one_le_two
  have heR (x) : R x=(belowMultiplier J m ζ x:ℂ) := by simp [R,freeFactor,belowMultiplier]
  have hB : (∫ y, R y ∂P)=(B:ℂ) := by simp_rw [heR]; exact integral_complex_ofReal
  let a := (coupling:ℂ)*b/(1+(coupling:ℂ)*(B:ℂ))
  have hu (x) : u x=R x*f x-a*R x := by dsimp [u,rankSolution,a,b,B,R]; push_cast; rfl
  have huI : MemLp u 2 P := by
    simpa only [funext hu] using hRf.sub (hR2.const_mul a)
  have hmU : (∫ y, u y ∂P) = b/(1+(coupling:ℂ)*(B:ℂ)) := by
    simp_rw [hu]
    rw [integral_sub hFi (hRi.const_mul _),integral_const_mul,hB]
    change b-a*(B:ℂ)=_
    dsimp only [a]; field_simp; ring
  refine ⟨huI,fun x => ?_,fun v hv hev => ?_⟩
  · rw [hu,hmU,mul_sub,←mul_assoc,hR,one_mul]
    dsimp only [a]
    rw [mul_left_comm ((massSq J m x:ℂ)-ζ),hR,mul_one]
    ring
  · let M := ∫ y, v y ∂P
    have hv' : v =ᵐ[P] fun x => R x*f x-((coupling:ℂ)*M)*R x := by
      filter_upwards [hev] with x hx
      change _+(coupling:ℂ)*M=_ at hx
      rw [←hx,mul_add,←mul_assoc,mul_comm (R x) _,hR]; ring
    have hM : M=b/(1+(coupling:ℂ)*(B:ℂ)) := by
      have h := integral_congr_ae hv'
      rw [integral_sub hFi (hRi.const_mul _),integral_const_mul,hB] at h
      change M = b-(coupling:ℂ)*M*B at h
      apply (eq_div_iff hd).mpr
      linear_combination h
    filter_upwards [hv'] with x hx
    rw [hx,hM,hu]; dsimp only [a]; ring

end UV.InvariantMass
