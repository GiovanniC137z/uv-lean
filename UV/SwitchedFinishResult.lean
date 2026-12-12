import UV.SwitchedFinishJet
/-! Proposition seam-switched-pair-uv. Mixed connected background
derivatives exist under the integral, and are smooth in the signed
electric charge at every finite order, including charge zero. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ} {ℓ:ℤ} {j:ℕ}

/-- Successive line derivatives in the indicated directions. -/
def switchMixed (F:SlabProbe T→ℂ) : (j:ℕ)→(Fin j→SlabProbe T)→SlabProbe T→ℂ
  | 0,_ => F
  | n+1,B => fun A=>lineDeriv ℝ (switchMixed F n (Fin.tail B)) A (B 0)

theorem switched_mixed_identity (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m) (hl:ℓ≠0)
    (e:ℝ) (B:Fin j→SlabProbe T) :
    switchMixed (switchConnected hT d κ m ℓ e) j B =
      fun A=>(Complex.I*e)^j * switchResponse hT d κ m ℓ 0 B e A -
        (if j=0 then switchVacuum hT d κ m ℓ e 0 else 0) := by
  induction j with
  | zero =>
    have eq : B=noMarks T := funext fun i=>Fin.elim0 i
    rw [eq]
    funext A
    simp [switchMixed,switchConnected,switchVacuum]
  | succ j ih =>
    funext A
    simp only [switchMixed,ih (Fin.tail B),lineDeriv]
    have h := ((switch_response_probe hT hd hk hm hl 0 (Fin.tail B) e A (B 0)).const_mul
      ((Complex.I*e)^j)).sub_const (if j=0 then switchVacuum hT d κ m ℓ e 0 else 0)
    rw [h.deriv,Fin.cons_self_tail,if_neg (Nat.succ_ne_zero _),sub_zero,pow_succ]
    ring

theorem switched_sign (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T) (e:ℝ) :
    switchResponse hT d κ m (-ℓ) n B e = switchResponse hT d κ m ℓ n B e := by
  funext A
  simp only [switchResponse,switchEntry,switchKill,Int.cast_neg,neg_sq]

theorem switched_vacuum_contraction (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m)
    (hl:ℓ≠0) (e:ℝ) (A:SlabProbe T) (θ:UnitAddCircle) :
    let μ := returnLaw hT d κ m
    Integrable (switchedPair hT d ℓ e A θ) μ ∧
    (∫ q,switchedPair hT d ℓ e A θ q ∂μ)=switchVacuum hT d κ m ℓ e A := by
  intro μ
  rw [funext (switched_contraction hT hd ℓ e A θ)]
  exact ⟨switch_entry_integrable hT hd hk hm hl 0 (noMarks T) e A,rfl⟩

/-- Arbitrary electric and probe orders, on the full ordered return.
The empty mark recovers the unprobed case. Reversal of the normal-circle
character leaves the coefficient unchanged. -/
theorem seam_switched_pair_uv (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m)
    (hl:ℓ≠0) (n k:ℕ) (B:Fin j→SlabProbe T) (A:SlabProbe T) :
    Integrable (fun q=>switchKill ℓ q * returnCost d q ^ n * switchMark hT d B q)
      (returnLaw hT d κ m) ∧
    ContDiff ℝ k (fun e:ℝ=>switchVacuum hT d κ m ℓ e A) ∧
    ContDiff ℝ k (fun e:ℝ=>switchMixed (switchConnected hT d κ m ℓ e) j B A) ∧
    (∀ e:ℝ,switchVacuum hT d κ m (-ℓ) e = switchVacuum hT d κ m ℓ e) := by
  refine ⟨switched_moments hT hd hk hm hl n B,
    switch_response_smooth hT hd hk hm hl A k 0 0 (noMarks T),?_,
    fun e=>switched_sign hT d κ m ℓ 0 (noMarks T) e⟩
  simp_rw [fun e=>switched_mixed_identity hT hd hk hm hl e B]
  apply ContDiff.sub
  · exact (ContDiff.pow (contDiff_const.mul Complex.ofRealCLM.contDiff) _).mul
      (switch_response_smooth hT hd hk hm hl A k 0 j B)
  · by_cases h:j=0
    · simp only [if_pos h]
      exact switch_response_smooth hT hd hk hm hl 0 k 0 0 (noMarks T)
    · simp only [if_neg h]
      exact contDiff_const


/-- Both exact frequency sewings of the cost on an admitted return.
Outside the slab the depth is extended by taking its absolute value.
This does not change the charge current on its occupied interval. -/
theorem switch_cost_sewn (hd:0<d) (q:ReturnHistory T) (slab:q.1.1∈returnTimes T) :
    let s := q.1.1.1
    let t := q.1.1.2
    let x := q.2.2.1
    let z := firstLift q
    let δ := fun _:Fin 3=>d
    let V := (2*π/d)^3
    let ν := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure ℝ)
    let P := fun a:OrderedHopWinding×ℝ=>pairCurrentSpectrum δ (firstR q) (lastR q)
      0 (t-s) x z (lastLift d q) a.1 a.2/(2*π)
    let C := fun k=>(∫ ξ,pairCoulombSpectrum δ s t (fun r=>|q.1.2.val r|)
      (fun _=>x) (fun _=>z) k ξ)/(2*π)/V
    Integrable P ν ∧ Summable C ∧ returnCost d q=(∫ a,P a ∂ν)/(2*V)+∑' k,C k := by
  intro s t x z δ V ν P C
  obtain ⟨hs,ht⟩ := switch_times slab
  have hr : 0<firstR q := q.1.2.property _ hs
  have hu : 0<lastR q := q.1.2.property _ ht
  obtain ⟨ip,ep⟩ := pair_spectrum_integrable hd hr hu 0 (t-s) x z (lastLift d q)
  have pos (v:ℝ) (hv:v∈Icc s t) : 0<q.1.2.val v :=
    q.1.2.property _ ⟨hs.1.trans hv.1,hv.2.trans ht.2⟩
  have i : IntegrableOn (fun v=>|q.1.2.val v|⁻¹) (Ioc s t) :=
    ((q.1.2.val.continuous.abs.continuousOn.inv₀
      (fun v hv=>(abs_pos.mpr (pos v hv).ne').ne')).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨_,ec⟩ := pair_coulomb_occupation (V:=V) hd (by unfold V;positivity)
    slab.2.1 (fun v=>|q.1.2.val v|) (fun _=>x) (fun _=>z)
    q.1.2.val.continuous.measurable.abs measurable_const measurable_const
    (fun _=>abs_nonneg _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact abs_pos.mpr (pos v (Ioc_subset_Icc_self hv)).ne') i
  refine ⟨ip,ec.summable,congrArg₂ (·+·) (congrArg (fun b=>b/(2*V)) ep.symm) ?_⟩
  refine Eq.trans ?_ ec.tsum_eq.symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [abs_of_pos (pos v (Ioc_subset_Icc_self hv))]

end UV.ClosedReturn
