import UV.WilsonPhotonIntervalWick

/-! Exact Wick expansion after integrating all the actual signed interval
marks on the original common marked return. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Matrix Finset Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal

private theorem scalar_marginal {ν : Measure PhotonSample} {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (t : Unit→IntervalSlot) :
    ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t) := by
  have id : (fun z i => Z (t i) z)=ᵐ[ν] (fun z => z ∘ (photonFeature ∘ t)) :=
    (ae_all_iff.mpr fun i => field.2 (t i)).mono fun _ h => funext h
  rw [Measure.map_congr id,osPositiveGaussian_projection _ _ field.1]

private theorem mapped_sum {A : Type*} (l : List A) (f : A→ℝ) :
    (l.map f).sum=∑ i : Fin l.length,f (l.get i) := by
  conv_lhs => rw [←List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

/-- The full expectation of any finite product of signed Wilson interval
readouts equals the finite list of labelled Wick pairings. Each pairing
has an absolutely integrable independent photon momentum for every edge,
with a single shared depth even for repeated endpoints. -/
theorem marked_return_wick_expansion {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p : ℕ} (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (x : Fin p→S→Torus) (mx : ∀ i,Measurable (x i)) :
    let X := fun (i : Fin p) (q : S×PhotonSample) => preparedInterval Z (g q.1,q.2) (axis i) (dir i) (x i q.1)
    let row := fun (P : List (Fin p×Fin p)) k s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k
    Integrable (fun q => ∏ i,X i q) (μ.prod ν) ∧
      (∫ q,∏ i,X i q ∂μ.prod ν)=((wilsonWickPartnerLists p).map (fun P => ∑' k,∫ s,row P k s ∂μ)).sum ∧
      ∀ P, (∑' k,∫⁻ s,ENNReal.ofReal |row P k s| ∂μ)<⊤ := by
  classical
  intro X row
  let t := fun i s => preparedSlot (axis i) (dir i) (g s,x i s)
  let c := fun i => if dir i then (1:ℝ) else -1
  have mt (i) : Measurable (t i) := (prepared_slot_measurable _ _).comp (mg.prodMk (mx i))
  have mX (i) : Measurable (X i) :=
    (hZ.comp (((mt i).comp measurable_fst).prodMk measurable_snd)).const_mul (c i)
  have mem (i) : MemLp (fun q => |X i q|) p (μ.prod ν) := by
    letI : Fact (1≤((p+1:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1≤p+1 by omega)⟩
    have h := shared_line_moments hd hZ (scalar_marginal field) (fun s => (g s).1) depth
      (fun _ : Unit => t i) (fun _ => mt i) (fun _ _ => rfl) (fun _ => c i)
      (p:=((p+1:ℕ):ℝ≥0∞)) (by simp) 1
    have hh := h.mono_exponent (show (p:ℝ≥0∞)≤((p+1:ℕ):ℝ≥0∞) by exact_mod_cast Nat.le_succ p)
    simpa only [dotProduct,Fintype.sum_unique,pow_one] using hh
  let B := fun q => ∑ i,|X i q|
  have bi : MemLp B p (μ.prod ν) := memLp_finset_sum univ fun i _ => mem i
  have bp (q) : 0≤B q := sum_nonneg fun i _ => abs_nonneg _
  have hi : Integrable (fun q => ∏ i,X i q) (μ.prod ν) := by
    apply bi.integrable_norm_pow'.mono' (Finset.measurable_prod _ fun i _ => mX i).aestronglyMeasurable
    apply Eventually.of_forall
    intro q
    rw [Real.norm_eq_abs,Finset.abs_prod,Real.norm_eq_abs,abs_of_nonneg (bp q)]
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=univ)
      (f:=fun i => |X i q|) (g:=fun _ => B q) (fun _ _ => abs_nonneg _)
      (fun i _ => single_le_sum (f:=fun i => |X i q|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have H (P : List (Fin p×Fin p)) := return_pairing_momenta hd g mg depth axis dir x mx P
  let pairs := wilsonWickPartnerLists p
  have per (s) : (∫ z,∏ i,X i (s,z) ∂ν)=∑ j : Fin pairs.length, ∑' k,row (pairs.get j) k s :=
    (signed_interval_wick field (g s) (fun i => (axis i,dir i,x i s))).2.trans (mapped_sum pairs _)
  refine ⟨hi,?_,fun P => (H P).1⟩
  rw [integral_prod _ hi,mapped_sum]
  calc
    _ = ∫ s,∑ j : Fin pairs.length,∑' k,row (pairs.get j) k s ∂μ := integral_congr_ae (.of_forall per)
    _ = ∑ j : Fin pairs.length,∫ s,∑' k,row (pairs.get j) k s ∂μ :=
      integral_finset_sum _ (fun j _ => (H (pairs.get j)).2.1)
    _ = _ := sum_congr rfl fun j _ => (H (pairs.get j)).2.2

end UV.WilsonCharge
