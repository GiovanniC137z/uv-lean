import UV.PairDiracTests

/-! Combine two absolute bounds in succession. Endpoints, the
spectral variable and the proper times all remain under the norm. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {ν : Measure Ω} [SFinite μ] [SFinite ν]
    {H : X → Y → ℂ} {F : X × Y → Ω → ℂ}

def compose (H : X → Y → ℂ) (F : X × Y → Ω → ℂ) (x : X) (z : Y × Ω) :=
  H x z.1*F (x,z.1) z.2

theorem compose_bound (hh : Bound μ H) (hf : Bound ν F) :
    Bound (μ.prod ν) (compose H F) := by
  obtain ⟨hm,A,ha,h⟩ := hh
  obtain ⟨fm,B,hb,g⟩ := hf
  refine ⟨?_,A*B,mul_nonneg ha hb,fun x => ?_⟩
  · exact (hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (fm.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  have hx : Measurable (H x) :=
    hm.comp ((show Measurable (fun _ : Y => x) from measurable_const).prodMk measurable_id)
  have hi : Integrable (compose H F x) (μ.prod ν) :=
    sew_int ⟨fm,B,hb,g⟩ (g:=fun y => (x,y)) (measurable_const.prodMk measurable_id)
      hx (h x).1
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  refine (integral_mono hi.norm.integral_prod_left ((h x).1.norm.mul_const B) ?_).trans ?_
  · intro y
    simp only [compose,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (g (x,y)).2 (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h x).2 hb

end UV.PairPlane.Diagonal
