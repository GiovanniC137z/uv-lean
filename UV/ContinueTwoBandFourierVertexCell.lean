import UV.ContinueTwoBandFourierCellMass

/-! Lebesgue measure on the actual half-open position cell is invariant
under shifting the origin and returning each displacement to that cell. -/

noncomputable section
open MeasureTheory Set

namespace UV.SectorPlane

def twoBandCellIndex (a b c : ℝ) (x : Spatial) : ℤ × ℤ × ℤ :=
  (⌊x 0/a⌋,⌊x 1/b⌋,⌊x 2/c⌋)

private theorem index_measurable (a b c : ℝ) : Measurable (twoBandCellIndex a b c) := by
  have h (i : Fin 3) (L : ℝ) : Measurable (fun x : Spatial => ⌊x i / L⌋) :=
    Int.measurable_floor.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.div_const L)
  exact (h 0 a).prodMk ((h 1 b).prodMk (h 2 c))

def twoBandCellReduce (a b c : ℝ) (x : Spatial) : Spatial :=
  x+repairTorusMomentum a b c (-(twoBandCellIndex a b c x))

theorem twoBand_cell_reduce_measurable (a b c : ℝ) : Measurable (twoBandCellReduce a b c) :=
  measurable_id.add ((measurable_of_countable (repairTorusMomentum a b c)).comp (index_measurable a b c).neg)

private theorem coordinate_mem {L : ℝ} (hL : 0 < L) (x : ℝ) (i : ℤ) :
    x+L*(i:ℝ) ∈ Ico 0 L ↔ i = -⌊x/L⌋ := by
  have he : (x+L*i)/L = x/L+(i:ℝ) := by field_simp
  have ht : x+L*i ∈ Ico 0 L ↔ ⌊(x+L*i)/L⌋ = 0 := by
    simp [Int.floor_eq_zero_iff,mem_Ico,div_lt_one hL,(le_div_iff₀ hL)]
  rw [ht,he,Int.floor_add_intCast]
  omega

theorem twoBand_cell_unique_lift {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x : Spatial) (i : ℤ × ℤ × ℤ) :
    x+repairTorusMomentum a b c i ∈ twoBandTorusCell a b c ↔ i = -twoBandCellIndex a b c x := by
  rcases i with ⟨r,s,t⟩
  change (_ ∈ Ico 0 a ∧ _ ∈ Ico 0 b ∧ _ ∈ Ico 0 c) ↔ _ = _
  change (x 0+a*r ∈ _ ∧ x 1+b*s ∈ _ ∧ x 2+c*t ∈ _) ↔ _
  simp only [coordinate_mem ha,coordinate_mem hb,coordinate_mem hc,Prod.mk.injEq,twoBandCellIndex,Prod.neg_mk]

theorem twoBand_cell_reduce_mem {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Spatial) :
    twoBandCellReduce a b c x ∈ twoBandTorusCell a b c :=
  (twoBand_cell_unique_lift ha hb hc _ _).mpr rfl

theorem twoBand_cell_origin_integral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x : Spatial) {f : Spatial → ℝ} (hi : IntegrableOn f (twoBandTorusCell a b c)) :
    (∫ y in twoBandTorusCell a b c, f (twoBandCellReduce a b c (y-x))) = ∫ y in twoBandTorusCell a b c, f y := by
  classical
  let D := twoBandTorusCell a b c
  have hd := twoBand_torus_cell_measurable a b c
  let F := D.indicator f
  have hF : Integrable F := (integrable_indicator_iff hd).mpr hi
  have hx : Integrable (fun y : Spatial => F (y+(-x))) :=
    (measurePreserving_add_right volume _).integrable_comp_of_integrable hF
  have he (y : Spatial) : (∑' i, F ((y+repairTorusMomentum a b c i)+(-x))) = f (twoBandCellReduce a b c (y-x)) := by
    have halg (i) : (y+repairTorusMomentum a b c i)+(-x) = (y-x)+repairTorusMomentum a b c i := by abel
    simp_rw [halg]
    rw [tsum_eq_single (-twoBandCellIndex a b c (y-x))]
    · exact indicator_of_mem (twoBand_cell_reduce_mem ha hb hc _) _
    · intro b hb'
      exact indicator_of_notMem (fun h => hb' ((twoBand_cell_unique_lift ha hb hc _ _).mp h)) _
  have hu := twoBand_torus_cell_unfold ha hb hc hx
  simpa only [he,integral_add_right_eq_self,F,D,integral_indicator hd] using hu

theorem twoBand_cell_origin_preserving {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x : Spatial) : MeasurePreserving (fun y => twoBandCellReduce a b c (y-x))
      (volume.restrict (twoBandTorusCell a b c)) (volume.restrict (twoBandTorusCell a b c)) := by
  let μ := (volume : Measure Spatial).restrict (twoBandTorusCell a b c)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr <| ne_top_of_le_ne_top (isCompact_closedBall (0:Spatial) (a+b+c)).measure_lt_top.ne
    (measure_mono fun y hy => by simpa using twoBand_torus_cell_norm hy)
  letI := hμ
  let d := fun y => twoBandCellReduce a b c (y-x)
  have hm : Measurable d := (twoBand_cell_reduce_measurable a b c).comp (measurable_id.sub measurable_const)
  refine ⟨hm,?_⟩
  change μ.map d = μ
  ext s hs
  rw [Measure.map_apply hm hs,← ofReal_setIntegral_one μ s,← ofReal_setIntegral_one μ (d ⁻¹' s)]
  apply congrArg ENNReal.ofReal
  rw [← integral_indicator (hm hs),← integral_indicator hs]
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hs
  have h := twoBand_cell_origin_integral ha hb hc x hi
  simpa only [d,Set.indicator_comp_right,Function.comp_def] using h

end UV.SectorPlane
