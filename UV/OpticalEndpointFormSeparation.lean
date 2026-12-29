import UV.OpticalEndpointFormAttain

/-! A positive spectral gap above the entire ground eigenspace follows by excluding normalized minimizing sequences orthogonal to that space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

def Orth (c:Closed ι q) (μ:ℝ) (x:c.Y):Prop:=
  ∀ v:c.Y,Minimal c μ v→⟪c.j v,c.j x⟫=0

def Isolated (c:Closed ι q) (μ:ℝ):Prop:=
  ∃ δ:ℝ,0<δ ∧ ∀ x:c.Y,Orth c μ x→(μ+δ)*‖c.j x‖^2≤‖x‖^2

include a f
theorem unit_sep (s:Tight c μ):
    ∃ δ:ℝ,0<δ ∧ ∀ x:c.Y,‖c.j x‖=1→Orth c μ x→ μ+δ≤‖x‖^2:=by
  by_contra! h
  choose y w m r using fun i:ℕ=>h _ (show 0<1/((i:ℝ)+1) by positivity)
  have t:Tendsto (fun i=>‖y i‖^2) atTop (𝓝 μ):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i:ℕ=>μ+1/((i:ℝ)+1)) atTop (𝓝 μ) by
        simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add μ) ?_
      (fun i=>(r i).le)
    exact fun i=>by simpa only [w,one_pow,mul_one] using f.lift c (y i)
  obtain ⟨k,_,v,b,u,z⟩:=compact c a f s y w t
  have j:Tendsto (fun i=>⟪c.j v,c.j (y (k i))⟫) atTop (𝓝 ⟪c.j v,c.j v⟫):=
    tendsto_const_nhds.inner (c.j.continuous.continuousAt.tendsto.comp b)
  have p:⟪c.j v,c.j v⟫=0:=tendsto_nhds_unique j
    (tendsto_const_nhds.congr' (.of_forall fun i=>(m (k i) v z).symm))
  rw [inner_self_eq_zero.mp p,norm_zero] at u
  exact zero_ne_one u

theorem isolated (s:Tight c μ):Isolated c μ:=by
  obtain ⟨δ,d,h⟩:=unit_sep c a f s
  refine ⟨δ,d,fun x m=>?_⟩
  by_cases b:c.j x=0
  · simp [b]
  have u:=norm_pos_iff.mpr b
  have k:=h (((‖c.j x‖⁻¹:ℝ):ℂ) • x) (by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ u.ne'])
    (by intro v w;rw [map_smul,inner_smul_right,m _ w,mul_zero])
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_pow,inv_pow,inv_mul_eq_div] at k
  exact (le_div_iff₀ (by positivity)).mp k

end Lowest

end UV.WilsonForm
