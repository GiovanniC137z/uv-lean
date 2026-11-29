import UV.ContinueOrderedTorusSlab

/-! Sewing the local onsite and instantaneous spatial operators reproduces
the composed kernel used in the Fredholm determinant, with no spatial or
temporal delta inserted into a joint Lebesgue integral. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ComplexConjugate
namespace UV.SectorPlane.OrderedOpenSlab
variable (G : OrderedOpenSlab)

private theorem time_to : MeasurePreserving (Prod.swap : Spatial × ℝ → TwoBandPoint)
    (G.positions.prod G.times) G.slab := by rw [G.slab_product]; exact measurePreserving_swap
private theorem time_from : MeasurePreserving (Prod.swap : TwoBandPoint → Spatial × ℝ)
    G.slab (G.positions.prod G.times) := by rw [G.slab_product]; exact measurePreserving_swap
private theorem space_to : MeasurePreserving (id : TwoBandPoint → _) (G.times.prod G.positions) G.slab := by
  rw [G.slab_product]; exact MeasurePreserving.id _
private theorem space_from : MeasurePreserving (id : TwoBandPoint → _) G.slab (G.times.prod G.positions) := by
  rw [G.slab_product]; exact MeasurePreserving.id _

private theorem slab_ae {P : TwoBandPoint → Prop} (h : ∀ᵐ x ∂G.times.prod G.positions, P x) : ∀ᵐ x ∂G.slab, P x := by
  rwa [G.slab_product]

private theorem slab_integral {F : TwoBandPoint → ℂ} (hi : Integrable F G.slab) :
    (∫ p, F p ∂G.slab) = ∫ s, ∫ y, F (s,y) ∂G.positions ∂G.times := by
  rw [G.slab_product] at hi ⊢
  exact integral_prod _ hi

theorem onsite_coe (upper : Bool) (f : G.space) :
    ∀ᵐ p ∂G.slab, G.onsite upper f p = ∫ s, twoBandSlabTemporalFactor upper G.φ G.m G.q p (s,p.2) * f (s,p.2) ∂G.times := by
  let H := G.timeCoordinates f
  let U := SlabFiber.operator G.positions G.times (G.onsiteFamily upper) H
  have hback : (G.onsite upper f : TwoBandPoint → ℂ) =ᵐ[G.slab] U ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving U G.time_from
  have hf : (H : Spatial × ℝ → ℂ) =ᵐ[G.positions.prod G.times] f ∘ Prod.swap := Lp.coeFn_compMeasurePreserving f G.time_to
  have hsec := ae_ae_of_ae_prod hf
  have hsec' : ∀ᵐ p ∂G.slab, ∀ᵐ s ∂G.times, H (p.2,s) = f (s,p.2) := by
    apply G.slab_ae
    exact quasiMeasurePreserving_snd.tendsto_ae.eventually hsec
  have he := G.time_from.quasiMeasurePreserving.ae_eq_comp (SlabFiber.operator_coe _ _ (G.onsiteFamily upper) H)
  filter_upwards [hback,he,hsec'] with p hb hr hh
  rw [hb,hr]
  apply integral_congr_ae
  filter_upwards [hh] with s hs
  exact congrArg (twoBandSlabTemporalFactor upper G.φ G.m G.q p (s,p.2)*·) hs

theorem hop_coe (f : G.space) :
    ∀ᵐ p ∂G.slab, G.hop f p = ∫ y, G.spatialValue p.1 p.2 y * f (p.1,y) ∂G.positions := by
  let H := G.spaceCoordinates f
  let V := SlabFiber.operator G.times G.positions G.spatialFamily H
  have hback : (G.hop f : TwoBandPoint → ℂ) =ᵐ[G.slab] V ∘ id := Lp.coeFn_compMeasurePreserving V G.space_from
  have hf : (H : TwoBandPoint → ℂ) =ᵐ[G.times.prod G.positions] f ∘ id := Lp.coeFn_compMeasurePreserving f G.space_to
  have hsec := ae_ae_of_ae_prod hf
  have hsec' : ∀ᵐ p ∂G.slab, ∀ᵐ y ∂G.positions, H (p.1,y) = f (p.1,y) := by
    apply G.slab_ae
    exact quasiMeasurePreserving_fst.tendsto_ae.eventually hsec
  have he := G.space_from.quasiMeasurePreserving.ae_eq_comp (SlabFiber.operator_coe _ _ G.spatialFamily H)
  filter_upwards [hback,he,hsec'] with p hb hr hh
  rw [hb,hr]
  apply integral_congr_ae
  filter_upwards [hh] with y hy
  exact congrArg (G.spatialValue p.1 p.2 y*·) hy

/-- Both blocks of the determinant's actual slab kernel factor into the
same instantaneous periodic Wilson hop and the appropriate causal inverse.
The equality holds in the identical L² space and at any real charge. -/
theorem slab_operator_eq_product (upper : Bool)
    (hp : ∀ t (n : ℤ × ℤ × ℤ) (x : Spatial), G.A (t,x+repairTorusMomentum G.L₁ G.L₂ G.L₃ n) = G.A (t,x)) :
    twoBandSlabOperator upper G.T G.spatial G.temporal G.mass.le G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2 =
      G.onsite upper * G.hop := by
  let K := twoBandBoundedSlabHop upper G.spatial G.temporal G.mass.le G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2
  have hK (p v : TwoBandPoint) : K.val p v =
      twoBandSlabTemporalFactor upper G.φ G.m G.q p (v.1,p.2) * G.spatialValue v.1 p.2 v.2 := by
    change twoBandSlabHopKernel upper G.A G.φ _ _ _ _ _ _ _ p v = _
    unfold twoBandSlabHopKernel spatialValue
    split_ifs with h
    · cases upper <;> simp only [twoBandDirectedSlabHop,twoBandSlabTemporalFactor,Bool.false_eq_true,
        if_false,if_true,twoBand_periodized_hop_hermitian G.A G.q G.g G.σ G.L₁ G.L₂ G.L₃ v.1 (hp v.1) v.2 p.2]
    · rw [mul_zero]
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have H := G.hop_coe f
  have H' : ∀ᵐ x ∂G.positions, ∀ᵐ s ∂G.times, G.hop f (s,x) = ∫ y, G.spatialValue s x y * f (s,y) ∂G.positions :=
    ae_ae_of_ae_prod (G.time_to.quasiMeasurePreserving.tendsto_ae.eventually H)
  have H'' : ∀ᵐ p ∂G.slab, ∀ᵐ s ∂G.times, G.hop f (s,p.2) = ∫ y, G.spatialValue s p.2 y * f (s,y) ∂G.positions := by
    apply G.slab_ae
    exact quasiMeasurePreserving_snd.tendsto_ae.eventually H'
  filter_upwards [SlabKernel.operator_coe G.slab K f,G.onsite_coe upper (G.hop f),H''] with p hKp hS hV
  change SlabKernel.operator G.slab K f p = G.onsite upper (G.hop f) p
  rw [hKp,hS]
  have hi : Integrable (fun v => K.val p v * f v) G.slab :=
    ((Lp.memLp f).integrable (by norm_num)).bdd_mul' ((K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun v => K.bounded p v)
  rw [G.slab_integral hi]
  apply integral_congr_ae
  filter_upwards [hV] with s hs
  rw [hs,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hK]; exact mul_assoc _ _ _

end UV.SectorPlane.OrderedOpenSlab
