import UV.NeutralTipHopReadout
import UV.NeutralTipLatticeWilson

/-! Physical one-hop vacuum entry at a fixed positive radial depth.
The photon expectation is taken after forming the actual fermionic column. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipMaxwell UV.NeutralTipCharge MeasureTheory Real Filter Set
open scoped ComplexInnerProductSpace ENNReal

private local instance (S : Type*) : LinearOrder (S⊕S) := WellOrderingRel.isWellOrder.linearOrder

/-- After the CAR limit is taken at each field realization, read the
physical negative orientation of the chord phase against the prepared pair. -/
theorem wilson_hop_readout (b : CellBasis) (P : Measure (MaxwellModes→ℝ)) [IsProbabilityMeasure P]
    (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ) (joint : Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2))
    (W : ℝ→Spatial→ℝ) (char : ∀ t e,
      (∫ A,Complex.exp (((e*Z t A:ℝ):ℂ)*Complex.I) ∂P) = (exp (-(e^2*W t.1 t.2.2)/2):ℂ)) :
    ∃ (S : Set (Position b)) (B : HilbertBasis S ℂ (Position b)) (i₀ : S) (u : S→Spatial→ℂ),
      (∀ i,u i =ᵐ[cellMeasure b] B i) ∧ (∀ x,u i₀ x=constantWave b) ∧
      ∀ {r κ : ℝ} (hr : 0<r), 0<κ → ∀ (e : ℝ) (G : Spatial→ℂ), Measurable G → (∀ z,‖G z‖≤1) →
      let F := fun A (x z : Spatial) => G z*Complex.exp ((((-e)*Z (⟨r,hr⟩,x,z) A:ℝ):ℂ)*Complex.I)
      let c := fun A (a : S×S) => ∫ q,star (u a.1 q.1*u a.2 q.2)*
        liftedPairKernel b (κ*r) (F A) q.1 q.2 ∂pairMeasure b
      ∃ w : (MaxwellModes→ℝ)→Matter (S⊕S),
        (∀ A,Tendsto (fun D => finiteHop Sum.inl Sum.inr (c A) D vacuum) atTop (nhds (w A))) ∧
        (∫ A,⟪pairState (Sum.inl i₀) (Sum.inr i₀),w A⟫ ∂P) =
          ∫ z,G z*(exp (-(e^2*W r z)/2):ℂ) ∂heatStepLaw (κ*r) := by
  classical
  obtain ⟨S,B,i₀,u,mu,rep,hc⟩ := constant_mode_basis b
  refine ⟨S,B,i₀,u,rep,hc,?_⟩
  intro r κ hr hκ e G mG cap F c
  let t := κ*r
  have ht : 0<t := mul_pos hκ hr
  let H := heatStepLaw t
  letI : IsProbabilityMeasure H := heat_step_probability ht
  let M := (cellMeasure b).prod H
  have hu (i) : MemLp (u i) 2 (cellMeasure b) := (Lp.memLp (B i)).ae_eq (rep i).symm
  have ou : Orthonormal ℂ (fun i => (hu i).toLp (u i)) := by
    have eqn (i) : (hu i).toLp (u i) = B i := by
      apply Lp.ext
      exact (hu i).coeFn_toLp.trans (rep i)
    simpa only [eqn] using B.orthonormal
  have mj : Measurable (fun q : (MaxwellModes→ℝ)×(Spatial×Spatial) => F q.1 q.2.1 q.2.2) := by
    have mz : Measurable (fun q : (MaxwellModes→ℝ)×(Spatial×Spatial) => Z (⟨r,hr⟩,q.2.1,q.2.2) q.1) :=
      joint.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    exact (mG.comp (measurable_snd.comp measurable_snd)).mul
      (Complex.continuous_exp.measurable.comp ((measurable_const.mul mz).complex_ofReal.mul_const _))
  have bd A x z : ‖F A x z‖≤1 := by simpa only [F,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one] using cap z
  have mf A : Measurable (Function.uncurry (F A)) := mj.comp (measurable_const.prodMk measurable_id)
  have col A := constant_mode_hop u mu hu ou i₀ hc Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) ht (F A) (mf A) (bd A)
  choose w limit overlap using col
  refine ⟨w,limit,?_⟩
  have fi A : Integrable (Function.uncurry (F A)) M :=
    (integrable_const (1:ℝ)).mono' (mf A).aestronglyMeasurable (ae_of_all _ fun q => bd A q.1 q.2)
  have ji : Integrable (fun q : (MaxwellModes→ℝ)×(Spatial×Spatial) => F q.1 q.2.1 q.2.2) (P.prod M) :=
    (integrable_const (1:ℝ)).mono' mj.aestronglyMeasurable (ae_of_all _ fun q => bd ..)
  have averaged (q : Spatial×Spatial) : (∫ A,F A q.1 q.2 ∂P)=
      G q.2*(exp (-(e^2*W r q.2)/2):ℂ) :=
    (integral_const_mul ..).trans (congrArg (G q.2 * ·) (by simpa only [neg_sq] using char (⟨r,hr⟩,q) (-e)))
  have row A x := lifted_pair_row ht b x (F A) ((mf A).comp (measurable_const.prodMk measurable_id)) (bd A x)
  have pos (A) : constantPairEntry b t (F A) =
      (constantWave b)^2*∫ q, F A q.1 q.2 ∂M := by
    rw [constantPairEntry]
    change _ = _*∫ q,(Function.uncurry (F A)) q ∂(cellMeasure b).prod H
    rw [integral_prod _ (fi A)]
    simp_rw [row]
    simp [constantWave,cellMeasure,H]
  have mi := ji.integral_prod_right
  simp_rw [overlap,pos]
  rw [integral_const_mul,integral_integral_swap ji]
  simp_rw [averaged]
  have I : Integrable (fun q : Spatial×Spatial => G q.2*(exp (-(e^2*W r q.2)/2):ℂ)) M := by
    simpa only [averaged] using mi
  rw [integral_prod _ I]
  simp only [integral_const,Complex.real_smul,←mul_assoc,constantWave,Complex.ofReal_inv,inv_pow,
    ←Complex.ofReal_pow,sq_sqrt (box_volume_pos b).le]
  have mass : (cellMeasure b).real univ = boxVolume b := by simp [cellMeasure,boxVolume,Measure.real]
  rw [mass]
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (box_volume_pos b).ne'),one_mul]

/-- The particle and hole occupy distinct species copies of the same
complete spatial basis. With z = y − x plus a period, the chord field integrates from
x to x+z. Its negative transports from the hole at y to the particle at x.
For each Maxwell realization the finite CAR hops
converge on the vacuum. Their constant-pair overlap, averaged over the
physical free Maxwell field, gives exactly the lifted heat-law integral. -/
theorem wilson_hop_vacuum_to_constant_pair (b : CellBasis) {d V : ℝ}
    (hd : 0<d) {δ : Fin 3→ℝ} (hδ : ∀ i,d≤δ i) (hV : 0<V) :
    ∃ (S : Set (Position b)) (B : HilbertBasis S ℂ (Position b)) (i₀ : S) (u : S→Spatial→ℂ)
      (P : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      (∀ i,u i =ᵐ[cellMeasure b] B i) ∧ (∀ x,u i₀ x=constantWave b) ∧ IsProbabilityMeasure P ∧
      IsProjectiveLimit (α:=fun _ => ℝ) P (UV.WilsonCharge.formCovariance MaxwellModes).family ∧
      Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      (∀ q,Z q =ᵐ[P] fun A => A (chordFeature hd hδ hV q)) ∧
      ∀ {r κ : ℝ} (hr : 0<r), 0<κ → ∀ (e : ℝ) (G : Spatial→ℂ), Measurable G → (∀ z,‖G z‖≤1) →
      let F := fun A (x z : Spatial) => G z*Complex.exp ((((-e)*Z (⟨r,hr⟩,x,z) A:ℝ):ℂ)*Complex.I)
      let c := fun A (a : S×S) => ∫ q,star (u a.1 q.1*u a.2 q.2)*
        liftedPairKernel b (κ*r) (F A) q.1 q.2 ∂pairMeasure b
      ∃ w : (MaxwellModes→ℝ)→Matter (S⊕S),
        (∀ A,Tendsto (fun D => finiteHop Sum.inl Sum.inr (c A) D vacuum) atTop (nhds (w A))) ∧
        (∫ A,⟪pairState (Sum.inl i₀) (Sum.inr i₀),w A⟫ ∂P) =
          ∫ z,G z*(exp (-(e^2*variance δ V r z)/2):ℂ) ∂heatStepLaw (κ*r) := by
  obtain ⟨P,Z,prob,field,joint,evaluation,characteristic⟩ := spatial_wilson_vacuum hd hδ hV
  letI := prob
  obtain ⟨S,B,i₀,u,rep,hc,hop⟩ :=
    wilson_hop_readout b P Z joint (variance δ V) characteristic
  exact ⟨S,B,i₀,u,P,Z,rep,hc,prob,field,joint,evaluation,hop⟩

/-- Full-lattice version. The periodized spatial hop and the physical
photon modes come from the same cell basis and its reciprocal lattice. -/
theorem reciprocal_cell_wilson_hop (b : CellBasis) :
    let lattice := reciprocalCell b
    let V := boxVolume b
    ∃ (S : Set (Position b)) (B : HilbertBasis S ℂ (Position b)) (i₀ : S) (u : S→Spatial→ℂ)
      (P : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      (∀ i,u i =ᵐ[cellMeasure b] B i) ∧ (∀ x,u i₀ x=constantWave b) ∧ IsProbabilityMeasure P ∧
      IsProjectiveLimit (α:=fun _ => ℝ) P (UV.WilsonCharge.formCovariance MaxwellModes).family ∧
      Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      (∀ q,Z q =ᵐ[P] fun A => A (latticeChordFeature lattice (box_volume_pos b) q)) ∧
      ∀ {r κ : ℝ} (hr : 0<r), 0<κ → ∀ (e : ℝ) (G : Spatial→ℂ), Measurable G → (∀ z,‖G z‖≤1) →
      let F := fun A (x z : Spatial) => G z*Complex.exp ((((-e)*Z (⟨r,hr⟩,x,z) A:ℝ):ℂ)*Complex.I)
      let c := fun A (a : S×S) => ∫ q,star (u a.1 q.1*u a.2 q.2)*
        liftedPairKernel b (κ*r) (F A) q.1 q.2 ∂pairMeasure b
      ∃ w : (MaxwellModes→ℝ)→Matter (S⊕S),
        (∀ A,Tendsto (fun D => finiteHop Sum.inl Sum.inr (c A) D vacuum) atTop (nhds (w A))) ∧
        (∫ A,⟪pairState (Sum.inl i₀) (Sum.inr i₀),w A⟫ ∂P) =
          ∫ z,G z*(exp (-(e^2*latticeVariance lattice V r z)/2):ℂ) ∂heatStepLaw (κ*r) := by
  intro lattice V
  obtain ⟨P,Z,prob,field,joint,evaluation,characteristic⟩ := cell_wilson_vacuum b
  letI := prob
  obtain ⟨S,B,i₀,u,rep,hc,hop⟩ :=
    wilson_hop_readout b P Z joint (latticeVariance lattice V) characteristic
  exact ⟨S,B,i₀,u,P,Z,rep,hc,prob,field,joint,evaluation,hop⟩

end UV.NeutralTipPair
