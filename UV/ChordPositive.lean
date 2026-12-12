import UV.ChordFlip

/-! A positive ordinary limit requires a lower bound uniform over finite sections.
At fixed width the Hilbert–Schmidt budget and the massive chiral inverse supply it. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


open private spinIndex from UV.RelativeChordDeterminantLimit
open Chiral

theorem relative_chord_ordinary_positive {m σ : ℝ} (hd : ChordFrame) (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hp : LatticePeriodic (hd.basis) A) {z : ℂ}
    (tr : Summable (fun k => ∑ i : Fin 4, relativeSpinMatrix hd hs e m hA (i,k) (i,k)))
    (lim : Tendsto (fun s : Finset TorusMode => (1+spinCut (relativeSpinMatrix hd hs e m hA) s).det)
      atTop (𝓝 z)) : 0 < z.re ∧ z.im=0 := by
  obtain ⟨B,_,bound⟩ := relative_chord_fourier_columns hd
  let U := B/σ^6
  let Y := fun i j : RelativeSpinMode => relativeFourierBlock hd hs e hA i.2 j.2 i.1 j.1
  let f := fun p : RelativeSpinMode × RelativeSpinMode => ‖Y p.1 p.2‖^2
  let g := fun q : TorusMode × TorusMode =>
    chargeInclusiveSquare (relativeFourierBlock hd hs e hA q.2 q.1)
  have pos q : 0≤g q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  obtain ⟨incol,_,outer,cost⟩ := bound σ hs e hA
  have sm : Summable g := (summable_prod_of_nonneg pos).mpr ⟨incol,outer⟩
  let u := f ∘ spinIndex
  have collapse q : (∑' ij : Fin 4 × Fin 4, u (q,ij)) = g q := by
    rw [tsum_fintype,Fintype.sum_prod_type]
    simp only [g,chargeInclusiveSquare,←Complex.sq_norm]; rfl
  have su : Summable u := (summable_prod_of_nonneg (f := u) (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => summable_of_finite_support (Set.toFinite _), by simpa only [collapse] using sm⟩
  have sf : Summable f := spinIndex.summable_iff.mp su
  have budget (s : Finset TorusMode) : squareSum (interaction hd hs e hA s) ≤ U := by
    apply le_trans _ (show (∑' p,f p) ≤ U from ?_)
    · exact (spin_double_sum f s).trans_le (sf.sum_le_tsum _ (fun _ _ => sq_nonneg _))
    calc
      (∑' p,f p) = ∑' p,u p := (spinIndex.tsum_eq f).symm
      _ = ∑' q,g q := by rw [su.tsum_prod]; simp only [collapse]
      _ ≤ _ := by rw [sm.tsum_prod]; exact cost
  let X := relativeSpinMatrix hd hs e m hA
  let τ := fun k => ∑ i : Fin 4, X (i,k) (i,k)
  have h (s : Finset TorusMode) := lower hm (kinetic_chiral hd s).1
    (interaction_chiral hd hs e hA s hp).1 (kinetic_chiral hd s).2.1 (kinetic_chiral hd s).2.2
    (interaction_chiral hd hs e hA s hp).2 (factor hd hs e hA s hm) (budget s)
  have re : 0 ≤ z.re := ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp lim) (fun s => (h s).1.le)
  have im : z.im=0 := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp lim) (tendsto_const_nhds.congr (fun s => (h s).2.1.symm))
  have trlim : Tendsto (fun s => (spinCut X s).trace) atTop (𝓝 (∑' k,τ k)) := by
    refine tr.hasSum.congr (fun s => Eq.symm ?_)
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_coe_sort s τ
  have nn : 0 < ‖z * Complex.exp (-(∑' k,τ k))‖ :=
    lt_of_lt_of_le (exp_pos _) (ge_of_tendsto' (lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp
      trlim.neg)).norm (fun s => (h s).2.2))
  refine ⟨re.lt_of_ne (fun eq => ?_),im⟩
  rw [show z=0 from Complex.ext eq.symm im,zero_mul,norm_zero] at nn
  exact lt_irrefl _ nn

end UV.RelativeSoft
