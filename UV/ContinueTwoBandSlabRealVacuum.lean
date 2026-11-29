import UV.ContinueTwoBandSlabReversal

/-! The signed and periodically gauged polygon integral is real with
the original finite-slab measure, including coincidences up to null sets. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace UV.SectorPlane

private abbrev Ix (n : ℕ) := Fin (2*n+2)

private def reindex {I X : Type*} [MeasurableSpace X] (e : Equiv.Perm I) :
    (I → X) ≃ᵐ (I → X) := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl X)

private theorem reindex_preserving {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (e : Equiv.Perm I) :
    MeasurePreserving (reindex (X:=X) e) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_arrowCongr' _ _ _ _ fun _ => MeasurePreserving.id μ

private def revEquiv (n : ℕ) : (Ix n → TwoBandPoint) ≃ᵐ (Ix n → TwoBandPoint) :=
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ Spatial (Ix n)
  let f := reindex (X:=ℝ) (Fin.revPerm.trans (Equiv.addRight (1 : Ix n)))
  let s := reindex (X:=Spatial) (Fin.revPerm : Equiv.Perm (Ix n))
  E.trans ((f.prodCongr s).trans E.symm)

private theorem slab_measures (T L₁ L₂ L₃ : ℝ) :
    twoBandSlabMeasure T L₁ L₂ L₃ =
    (volume.restrict (Icc (-T) T)).prod (volume.restrict (twoBandTorusCell L₁ L₂ L₃)) := by
  rw [Measure.prod_restrict]; rfl

private theorem rev_preserving (n : ℕ) (T L₁ L₂ L₃ : ℝ) :
    let μ := Measure.pi (fun _ : Ix n => twoBandSlabMeasure T L₁ L₂ L₃)
    MeasurePreserving (revEquiv n) μ μ := by
  intro μ
  dsimp only [μ]
  rw [slab_measures]
  let t := volume.restrict (Icc (-T) T)
  let x := volume.restrict (twoBandTorusCell L₁ L₂ L₃)
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ Spatial (Ix n)
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ Spatial (Ix n) (fun _=>t) (fun _=>x)
  exact (hE.symm E).comp (((reindex_preserving t _).prod (reindex_preserving x _)).comp hE)

private theorem neighboring_distinct {r : ℕ} (μ : Measure ℝ) [SigmaFinite μ] [NoAtoms μ]
    (i j : Fin (r+1)) (h : i ≠ j) :
    ∀ᵐ t : Fin (r+1) → ℝ ∂Measure.pi (fun _ => μ), t i ≠ t j := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h.symm
  let ν := Measure.pi (fun _ : Fin r => μ)
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => μ) i
  have hae : ∀ᵐ p : ℝ × (Fin r → ℝ) ∂μ.prod ν, p.1 ≠ p.2 k := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst ((continuous_apply k).comp continuous_snd)).measurableSet).2
    filter_upwards with s
    exact (Measure.ae_eval_ne (fun _ => μ) k s).mono fun _ hz => hz.symm
  filter_upwards [he.quasiMeasurePreserving.ae hae] with w hw
  change w i ≠ w (i.succAbove k) at hw
  rwa [hk] at hw

/-- Reality before summing the logarithm, with independent original
carrier times in the symmetric slab and all spatial lattice windings. -/
theorem twoBand_slab_weighted_polygon_real (n : ℕ) (T : ℝ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) (w : (Ix n → TwoBandPoint) → ℝ)
    (hw : ∀ v, w (twoBandReversePolygon v) = w v) :
    let μ := Measure.pi (fun _ : Ix n => twoBandSlabMeasure T L₁ L₂ L₃)
    let F := fun v => (w v : ℂ)*twoBandSlabPolygon n A φ m q g σ L₁ L₂ L₃ v
    (∫ v, F v ∂μ) = conj (∫ v, F v ∂μ) := by
  intro μ F
  have hx : ∀ᵐ v ∂μ, ∀ i, (v i).2 ∈ twoBandTorusCell L₁ L₂ L₃ := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Ix n => twoBandSlabMeasure T L₁ L₂ L₃) i).ae
      (p := fun p : TwoBandPoint => p.2 ∈ twoBandTorusCell L₁ L₂ L₃) (twoBand_slab_cell_ae T L₁ L₂ L₃)
  have ht : ∀ᵐ v ∂μ, ∀ i, (v i).1 ≠ (v (i+1)).1 := by
    dsimp only [μ]
    rw [slab_measures]
    let t := volume.restrict (Icc (-T) T)
    let x := volume.restrict (twoBandTorusCell L₁ L₂ L₃)
    have hE := measurePreserving_arrowProdEquivProdArrow ℝ Spatial (Ix n) (fun _=>t) (fun _=>x)
    have h (i : Ix n) : i ≠ i+1 := by
      intro he
      have hz : (0:Ix n) = 1 := add_left_cancel (a:=i) (by rw [add_zero]; exact he)
      exact zero_ne_one hz
    have hh := ae_all_iff.mpr (fun i : Ix n => neighboring_distinct t i (i+1) (h i))
    exact hE.quasiMeasurePreserving.ae ((MeasureTheory.Measure.quasiMeasurePreserving_fst (ν := Measure.pi (fun _ : Ix n => x))).ae hh)
  rw [←integral_conj,←(rev_preserving n T L₁ L₂ L₃).integral_comp' F]
  apply integral_congr_ae ((ht.and hx).mono (fun v h => ?_))
  change (w (twoBandReversePolygon v) : ℂ) * _ = conj ((w v : ℂ) * _)
  rw [hw,map_mul,Complex.conj_ofReal]
  exact congrArg _ (twoBand_slab_polygon_reverse n A φ m q g σ L₁ L₂ L₃ hp v h.1 h.2)

theorem twoBand_slab_polygon_real (n : ℕ) (T : ℝ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) :
    let μ := Measure.pi (fun _ : Ix n => twoBandSlabMeasure T L₁ L₂ L₃)
    let F := twoBandSlabPolygon n A φ m q g σ L₁ L₂ L₃
    (∫ v, F v ∂μ) = conj (∫ v, F v ∂μ) := by
  simpa only [Complex.ofReal_one,one_mul] using
    twoBand_slab_weighted_polygon_real n T A φ m q g σ L₁ L₂ L₃ hp (fun _ => 1) (fun _ => rfl)

end UV.SectorPlane
