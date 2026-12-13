import UV.MeasuredFinishSpectrum

noncomputable section
namespace UV.SignedVelocity
open MeasureTheory Complex

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- On a velocity fiber the spectral coordinate has two equal-weight
values. The zero component is excluded only almost everywhere. -/
def level (M v : ℝ) : ℂ := ↑(M / |v|)

def multiplier (M : ℝ) (v : Ω → ℝ) (ν : Measure Ω) (X : ℂ) :=
  ∫ y, if v y = 0 then 0 else (X + (M:ℂ)^2 / (v y:ℂ)^2)⁻¹ ∂ν

def mean (ν : Measure Ω) (p n : Ω → ℂ) := ∫ y, (p y+n y)/2 ∂ν

theorem symmetric_slice {M t : ℝ} {z : ℂ}
    (hp : level M t - z ≠ 0) (hn : -level M t - z ≠ 0) :
    ((level M t - z)⁻¹ + (-level M t - z)⁻¹)/2 =
      z * (-(z^2) + (M:ℂ)^2 / (t:ℂ)^2)⁻¹ := by
  have sq : (M:ℂ)^2 / (t:ℂ)^2 = level M t ^ 2 := by
    unfold level
    rw [←ofReal_pow,←ofReal_pow,←ofReal_div,←ofReal_pow,div_pow,sq_abs]
  have e : -(z^2) + level M t ^ 2 = -(level M t-z)*(-level M t-z) := by ring
  rw [sq,e]
  field_simp
  ring

theorem velocity_resolvent {M : ℝ} {z : ℂ} {v : Ω → ℝ}
    (hv : ∀ᵐ y ∂ν, v y ≠ 0)
    (hp : ∀ᵐ y ∂ν, level M (v y) - z ≠ 0)
    (hn : ∀ᵐ y ∂ν, -level M (v y) - z ≠ 0) :
    mean ν (fun y => (level M (v y)-z)⁻¹) (fun y => (-level M (v y)-z)⁻¹)
      = z * multiplier M v ν (-(z^2)) := by
  rw [mean,multiplier,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv,hp,hn] with y ht h₁ h₂
  rw [if_neg ht]
  exact symmetric_slice h₁ h₂

/-- The two equations are the components of (T − λ|1⟩⟨1| − z)g = 1
on the signed law. The denominator is derived from solvability. -/
theorem signed_readout {M : ℝ} {z : ℂ} {v : Ω → ℝ}
    (hv : ∀ᵐ y ∂ν, v y ≠ 0)
    (hp : ∀ᵐ y ∂ν, level M (v y) - z ≠ 0)
    (hn : ∀ᵐ y ∂ν, -level M (v y) - z ≠ 0)
    (l : ℝ) (p n : Ω → ℂ)
    (gp : ∀ᵐ y ∂ν, (level M (v y)-z)*p y - l*mean ν p n = 1)
    (gn : ∀ᵐ y ∂ν, (-level M (v y)-z)*n y - l*mean ν p n = 1) :
    let a := z * multiplier M v ν (-(z^2))
    1-l*a ≠ 0 ∧ mean ν p n = a/(1-l*a) := by
  intro a
  have h : mean ν p n = (1+l*mean ν p n)*a := by
    unfold a
    rw [←velocity_resolvent hv hp hn]
    conv_rhs => rhs; unfold mean
    rw [←integral_const_mul]
    conv_lhs => unfold mean
    apply integral_congr_ae
    filter_upwards [gp,gn,hp,hn] with y ep en up un
    have pe : p y = (1+l*mean ν p n)*(level M (v y)-z)⁻¹ := by
      rw [← div_eq_mul_inv,eq_div_iff up,mul_comm]
      exact sub_eq_iff_eq_add.mp ep
    have ne : n y = (1+l*mean ν p n)*(-level M (v y)-z)⁻¹ := by
      rw [← div_eq_mul_inv,eq_div_iff un,mul_comm]
      exact sub_eq_iff_eq_add.mp en
    rw [pe,ne]
    ring
  have e : mean ν p n * (1-l*a) = a := by linear_combination h
  have nz : 1-l*a ≠ 0 := by
    intro he
    rw [he,mul_zero] at e
    rw [←e,mul_zero,sub_zero] at he
    exact one_ne_zero he
  exact ⟨nz,(eq_div_iff nz).mpr e⟩

/-- Conversely, at a regular point of the free resolvent the displayed
nonvanishing denominator constructs the two L² components explicitly. -/
theorem construct_signed {M : ℝ} {z : ℂ} {v : Ω → ℝ}
    (hv : ∀ᵐ y ∂ν, v y ≠ 0)
    (hp : ∀ᵐ y ∂ν, level M (v y) - z ≠ 0)
    (hn : ∀ᵐ y ∂ν, -level M (v y) - z ≠ 0)
    (ip : MemLp (fun y => (level M (v y)-z)⁻¹) 2 ν)
    (ineg : MemLp (fun y => (-level M (v y)-z)⁻¹) 2 ν)
    (l : ℝ) (nz : 1-l*(z * multiplier M v ν (-(z^2))) ≠ 0) :
    let a := z * multiplier M v ν (-(z^2))
    ∃ p n : Ω → ℂ, MemLp p 2 ν ∧ MemLp n 2 ν ∧
      (∀ᵐ y ∂ν, (level M (v y)-z)*p y - l*mean ν p n = 1) ∧
      (∀ᵐ y ∂ν, (-level M (v y)-z)*n y - l*mean ν p n = 1) ∧
      mean ν p n = a/(1-l*a) := by
  intro a
  let k := (1-l*a)⁻¹
  let p := fun y => k * (level M (v y)-z)⁻¹
  let n := fun y => k * (-level M (v y)-z)⁻¹
  have avg : mean ν p n = a/(1-l*a) := by
    rw [div_eq_inv_mul]
    change mean ν p n = k * (z * multiplier M v ν (-(z^2)))
    rw [←velocity_resolvent hv hp hn,mean,mean,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold p n
    ring
  change 1-l*a ≠ 0 at nz
  refine ⟨p,n,ip.const_mul k,ineg.const_mul k,?_,?_,avg⟩
  · filter_upwards [hp] with y hy
    rw [avg]
    unfold p k
    field_simp
  · filter_upwards [hn] with y hy
    rw [avg]
    unfold n k
    field_simp
end UV.SignedVelocity
