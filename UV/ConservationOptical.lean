import UV.ConservationResolution

/-! Remove a single total-momentum variable directly from the unitary packet identity. Each fixed incoming vector gives a measurable row, unique modulo null sets, with a norm bound and an absolutely summed positive channel formula. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable [SigmaFinite μ] {diamond : Plane E} {T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}
  {v : F} {a b : K → F}

omit [CompleteSpace F] in
theorem Plane.HasConservedPacketRow.region (h : diamond.HasConservedPacketRow T v a) (j : ℕ) :
    ∀ᵐ k ∂μ, k ∈ spanningSets μ j →
      T diamond (indicatorConstLp 2 (measurableSet_spanningSets μ j)
        (measure_spanningSets_lt_top μ j).ne v) k = a k := by
  filter_upwards [h _ (measurableSet_spanningSets μ j) (measure_spanningSets_lt_top μ j)] with k he
  exact fun hk => he.trans (indicator_of_mem hk _)

omit [CompleteSpace F] in
theorem Plane.HasConservedPacketRow.unique (h : diamond.HasConservedPacketRow T v a)
    (h' : diamond.HasConservedPacketRow T v b) : a=ᵐ[μ] b := by
  filter_upwards [ae_all_iff.2 h.region,ae_all_iff.2 h'.region] with k hk hk'
  exact (hk _ (mem_spanningSetsIndex μ k)).symm.trans (hk' _ (mem_spanningSetsIndex μ k))

omit [CompleteSpace F] in
theorem Plane.HasConservedPacketRow.measurable (h : diamond.HasConservedPacketRow T v a) :
    AEStronglyMeasurable a μ := by
  have hg (j : ℕ) : AEStronglyMeasurable a (μ.restrict (spanningSets μ j)) := by
    refine (Lp.aestronglyMeasurable
      (T diamond (indicatorConstLp 2 (measurableSet_spanningSets μ j)
        (measure_spanningSets_lt_top μ j).ne v))).restrict.congr ?_
    filter_upwards [ae_restrict_of_ae (h.region j),ae_restrict_mem (measurableSet_spanningSets μ j)]
      with k he hk
    exact he hk
  simpa [iUnion_spanningSets] using aestronglyMeasurable_iUnion_iff.mpr hg

theorem Plane.Conserves.bounded (H : diamond.Conserves T)
    (hS : (diamond.physicalScattering T)† * diamond.physicalScattering T = 1) (v : F) :
    ∀ᵐ k ∂μ, ‖diamond.totalRow T v k‖ ≤ 2*‖v‖ := by
  filter_upwards [diamond.physical_optical_fibre T hS v _ (H.row v)] with k hk
  have e := (Complex.im_le_norm (inner ℂ v (diamond.totalRow T v k))).trans (norm_inner_le_norm _ _)
  nlinarith [norm_nonneg (diamond.totalRow T v k),norm_nonneg v]

theorem Plane.Conserves.optical (H : diamond.Conserves T)
    (hS : (diamond.physicalScattering T)† * diamond.physicalScattering T = 1) (v : F)
    {N : Type*} {X : N → Type*} [∀ n, MeasurableSpace (X n)]
    (phase : K → Plane E → (n : N) → Measure (X n))
    (U : (k : K) → F ≃ₗᵢ[ℂ] Lp ℂ 2 (diamond.physicalIntermediateMeasure (phase k))) :
    ∃ a : K → F, AEStronglyMeasurable a μ ∧ diamond.HasConservedPacketRow T v a ∧
      (∀ b,diamond.HasConservedPacketRow T v b → b=ᵐ[μ] a) ∧
      ∀ᵐ k ∂μ, let f := U k (a k)
        ‖a k‖≤2*‖v‖ ∧
        (∀ n, Integrable (fun x : X n => ‖f (Sigma.mk n x)‖^2) (phase k diamond n)) ∧
        HasSum (fun n => ∫ x, ‖f (Sigma.mk n x)‖^2 ∂phase k diamond n)
          (2*(inner ℂ v (a k)).im) := by
  refine ⟨_,(H.row v).measurable,H.row v,fun _ hb => hb.unique (H.row v),?_⟩
  filter_upwards [H.bounded hS v,
    diamond.physical_optical_fibre_channels T hS v _ (H.row v) phase U] with k hk he
  exact ⟨hk,he⟩

end UV.SectorPlane
