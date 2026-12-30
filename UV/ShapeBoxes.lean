import UV.ShapeSampling

/-! Scale all four reciprocal basis vectors by the same positive mesh. Relabeling is a bijection of the actual reciprocal lattices. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



def physical (b : NormalReciprocalBasis) (δ : ℝ) := (2*π)^4/(δ^4*cellVolume b)

theorem physical_positive (b : NormalReciprocalBasis) (hd : 0<δ) : 0 < physical b δ := by
  have := cellVolume_pos b
  unfold physical
  positivity

theorem physical_limit (b : NormalReciprocalBasis) :
    Tendsto (physical b) (𝓝[>] 0) atTop := by
  have hd : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun x : ℝ => x^4*cellVolume b) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (hd.pow 4).mul_const (cellVolume b),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using
      mul_pos (pow_pos hx _) (cellVolume_pos b)
  unfold physical
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp hz).const_mul_atTop (by positivity)

theorem membership (b c : NormalReciprocalBasis) (hc : ∀ i, c i=δ • b i) {x : V}
    (hx : x∈NormalReciprocalLattice b) : δ • x ∈ NormalReciprocalLattice c := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact Submodule.subset_span ⟨i,hc i⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ n hx

def dilate (b c : NormalReciprocalBasis) (hd : 0<δ) (hc : ∀ i,c i=δ • b i) :
    NormalReciprocalLattice b ≃ NormalReciprocalLattice c where
  toFun k := ⟨δ • (k:V),membership b c hc k.property⟩
  invFun k := ⟨δ⁻¹ • (k:V),membership c b
    (fun i => by rw [hc,inv_smul_smul₀ hd.ne']) k.property⟩
  left_inv k := Subtype.ext (inv_smul_smul₀ hd.ne' (k:V))
  right_inv k := Subtype.ext (smul_inv_smul₀ hd.ne' (k:V))

theorem normalized_sum (b c : NormalReciprocalBasis) (hd : 0<δ) (hc : ∀ i,c i=δ • b i)
    (f : V → ℝ) (hi : Integrable (fun x => f (sample b δ x))) :
    (∑' k : NormalReciprocalLattice c, f k)/physical b δ =
      (∫ x,f (sample b δ x))/(2*π)^4 := by
  rw [← (dilate b c hd hc).tsum_eq (fun k => f (k:V)),cell_integral b hd f hi,physical,
    div_div_eq_mul_div,mul_comm _ (δ^4*cellVolume b)]
  rfl

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}
theorem expanding (b : NormalReciprocalBasis) (c : ι → NormalReciprocalBasis)
    (hd : Tendsto d l (𝓝[>] 0)) (hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j)
    (f : ι → V → ℝ) (F : V → ℝ) (hf : ∀ i, Measurable (f i))
    (hl : ∀ x : V, x ≠ 0 → Tendsto (fun i => f i (sample b (d i) x)) l (𝓝 (F x)))
    {C : ℝ} (ha : 0<a) (hC : 0≤C)
    (h : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ C*photon a x) :
    Tendsto (fun i => (∑' k : NormalReciprocalLattice (c i), f i k)/physical b (d i))
      l (𝓝 ((∫ x, F x)/(2*π)^4)) := by
  obtain ⟨W,hW,hb⟩ := singular_majorant b ha
  have hd' := (tendsto_nhdsWithin_iff.mp hd).2
  have hp : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖f i (sample b (d i) x)‖ ≤ C*W x := by
    filter_upwards [hd',h] with i hi hi'
    exact (hb _ hi).mono fun x hx => (hi' _).trans (mul_le_mul_of_nonneg_left hx hC)
  have hm (i : ι) := ((hf i).comp (sample_measurable b (d i))).aestronglyMeasurable (μ:=volume)
  have H := tendsto_integral_filter_of_dominated_convergence (fun x => C*W x)
    (F := fun i x => f i (sample b (d i) x)) (f := F) (.of_forall hm) hp (hW.const_mul C)
    ((show ∀ᵐ x : V ∂volume, x≠0 by simp [ae_iff]).mono hl)
  apply (H.div_const ((2*π)^4)).congr'
  filter_upwards [hd',hc,hp] with i hi hi' hp'
  exact (normalized_sum b (c i) hi hi' (f i) ((hW.const_mul C).mono' (hm i) hp')).symm

end UV.FixedShape
