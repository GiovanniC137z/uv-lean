import UV.ThermalFinishPrimitive

/-! Conjugate pairing with arbitrary measurable Coulomb primitives.
The real switch is attached to the ending time of each interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace UV.SectorPlane.Instantaneous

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

private theorem rev_next {n : ℕ} (i : Ix n) : (i+1).rev+1 = i.rev := by
  apply Fin.ext
  have hb := i.isLt
  simp only [Fin.val_add,Fin.val_rev,Fin.val_one]
  by_cases h : i.val+1 < 2*n+2
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1=2*n+2 := by omega
    rw [he,Nat.mod_self]
    simp only [zero_add]
    rw [show 2*n+2-1+1=2*n+2 by omega, Nat.mod_self]; omega


def phaseWeight {n : ℕ} (P : TwoBandPoint → ℝ) (q : ℝ) (h : ℝ → ℝ)
    (v : Ix n → TwoBandPoint) :=
  ∏ i, (h (v (i+1)).1 : ℂ)*phase P q (v i) (v (i+1))

theorem phase_reverse {n : ℕ} (P : TwoBandPoint → ℝ) (q : ℝ) (h : ℝ → ℝ)
    (v : Ix n → TwoBandPoint) :
    phaseWeight P q h (twoBandReversePolygon v) = conj (phaseWeight P q h v) := by
  have hrev (i : Ix n) : twoBandReversePolygon v i = ((v (i.rev+1)).1,(v i.rev).2) := rfl
  have H (i : Ix n) :
      phase P q (twoBandReversePolygon v i) (twoBandReversePolygon v (i+1)) =
        conj (phase P q (v i.rev) (v (i.rev+1))) := by
    simp only [phase,hrev,rev_next,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,
      Complex.conj_ofReal,Complex.ofReal_sub,map_sub]
    congr 1
    ring
  simp only [phaseWeight,H,Finset.prod_mul_distrib,map_mul,map_prod,Complex.conj_ofReal]
  congr 1
  · simp only [hrev,rev_next]
    exact (Equiv.prod_comp Fin.revPerm (fun i : Ix n => (h (v i).1 : ℂ))).trans
      (Equiv.prod_comp (Equiv.addRight (1:Ix n)) (fun i => (h (v i).1 : ℂ))).symm
  · exact Equiv.prod_comp Fin.revPerm (fun i : Ix n => conj (phase P q (v i) (v (i+1))))

/-- Reality before summing the logarithm, with independent original
carrier times in the symmetric slab and all spatial lattice windings. -/
theorem weighted_polygon_real (n : ℕ) (T : ℝ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) (w : (Ix n → TwoBandPoint) → ℂ)
    (hw : ∀ v, w (twoBandReversePolygon v) = conj (w v)) :
    let μ := Measure.pi (fun _ : Ix n => twoBandSlabMeasure T L₁ L₂ L₃)
    let F := fun v => w v*twoBandSlabPolygon n A φ m q g σ L₁ L₂ L₃ v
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
  change (w (twoBandReversePolygon v) : ℂ) * _ = conj (w v * _)
  rw [hw,map_mul]
  exact congrArg _ (twoBand_slab_polygon_reverse n A φ m q g σ L₁ L₂ L₃ hp v h.1 h.2)

variable (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable A)
    {P : TwoBandPoint → ℝ} (hP : Measurable P) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)

def switchedSlabCycle (n : ℕ) : ℂ :=
  let μ := twoBandSlabMeasure T L₁ L₂ L₃
  let K := fun u => switchSlabInput (block hA hP hm q g hσ h₁ h₂ h₃ u) h hh hb
  ∫ x, ∫ y, (SlabKernel.oddChain μ (K true) (K false) n).val x y * (K false).val y x ∂μ ∂μ

theorem switched_slab_cycle_real
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) (n : ℕ) :
    let C := switchedSlabCycle T hA hP hm q g hσ h₁ h₂ h₃ h hh hb n
    C = conj C := by
  dsimp only [switchedSlabCycle]
  rw [SlabKernel.closed_cycle_vertex_integral]
  let K := fun u => switchSlabInput (block hA hP hm q g hσ h₁ h₂ h₃ u) h hh hb
  have he (v : Fin (2*n+2) → TwoBandPoint) :
      (∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i))) =
        phaseWeight P q h v * twoBandSlabPolygon n A 0 m q g σ L₁ L₂ L₃ v := by
    unfold phaseWeight twoBandSlabPolygon
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [finRotate_succ_apply]
    unfold SlabKernel.cycleSlot
    split_ifs with hi <;> simp [hi,K,switchSlabInput,block,edge,mul_assoc]
  change (∫ v : Fin (2*n+2) → TwoBandPoint, ∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i)) ∂_) = conj (∫ v : Fin (2*n+2) → TwoBandPoint, ∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i)) ∂_)
  simp_rw [he]
  exact weighted_polygon_real n T A 0 m q g σ L₁ L₂ L₃ hp _ (phase_reverse P q h)

end UV.SectorPlane.Instantaneous
