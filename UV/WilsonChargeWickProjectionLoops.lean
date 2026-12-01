import UV.WilsonChargeWickProjectionHops
import UV.ContinueWilsonFreeDecay
import UV.ContinueWilsonFreeVacuum

/-! Positive majorants for individual signed Wick terms of closed charged
lines with at least two visits. No common-length average or cancellation is
used to sum a charged circulation in this class. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset Real UV.FurtherCurvatureShell
open scoped ENNReal Matrix.Norms.L2Operator ComplexConjugate

/-- Ordered spin word using the physical free inverse at visit coefficient one. -/
def physicalVisitWord {n : ℕ} (m w : ℝ) (g : WilsonGeometry) (axis : Fin n→Fin 4)
    (dir : Fin n→Bool) (off : Fin n→TorusMode) (k : TorusMode) : DiracMatrix :=
  (List.ofFn fun i => ((wilsonPrincipal m w (k+off i):ℂ) • (1:DiracMatrix)+
      wilsonFreeHop w (k+off i) (fun j => (g.2 j:ℝ)))⁻¹*
      wilsonVisitSpin (axis i) (if dir i then 1 else -1) (g.2 (axis i)) w).prod

private theorem spin_bound {w : ℝ} (hw : 0≤w) (h : HopLength) (j : Fin 4) (dir : Bool) :
    ‖wilsonVisitSpin j (if dir then 1 else -1) h w‖≤(1+w)/2 := by
  have gam : ‖euclideanGamma j‖=1 := by
    simpa only [osAxis,diracSlash_single,one_smul,Complex.ofReal_one,EuclideanSpace.norm_single,norm_one]
      using wilson_slash_opnorm (osAxis j).val
  have hs : |(if dir then 1 else -1:ℝ)|=1 := by cases dir <;> norm_num
  have hp : 0<2*(h:ℝ) := by have := h.2.1; linarith
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,norm_one,gam,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,hs,abs_of_nonneg hw,abs_of_pos hp,
    abs_of_pos (by norm_num : 0<(2:ℝ))]
  have b := one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ)) (by linarith only [h.2.1] : 2 ≤ 2*(h:ℝ))
  linarith

private theorem visit_word_major {m w : ℝ} (hm : 0<m) (hw : 0≤w) {n : ℕ}
    (g : WilsonGeometry) (axis : Fin (n+2)→Fin 4) (dir : Fin (n+2)→Bool)
    (off : Fin (n+2)→TorusMode) (k : TorusMode) :
    ‖(physicalVisitWord m w g axis dir off k).trace‖ₑ ≤
      ENNReal.ofReal (4*((1+w)/(2*m))^(n+2))*ENNReal.ofReal (∏ i,wilsonChargedFactor (k+off i)) := by
  let c := (1+w)/(2*m)
  have hc : 0≤c := by dsimp [c]; positivity
  have trace (M : DiracMatrix) : ‖M.trace‖ ≤ 4*‖M‖ := by
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun i _ => wilson_matrix_entry_le_opnorm M i i)).trans_eq (by simp [nsmul_eq_mul])
  have f (k : TorusMode) : ‖((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k
      (fun j => (g.2 j:ℝ)))⁻¹‖≤m⁻¹*wilsonChargedFactor k := by
    apply (wilson_physical_free_bound hm hw k _).trans_eq
    unfold wilsonPrincipal wilsonChargedFactor
    field_simp [show m+4*w≠0 by positivity]
  have spin (i : Fin (n+2)) (k : TorusMode) : ‖((wilsonPrincipal m w (k+off i):ℂ) • (1:DiracMatrix)+
      wilsonFreeHop w (k+off i) (fun j => (g.2 j:ℝ)))⁻¹*
      wilsonVisitSpin (axis i) (if dir i then 1 else -1) (g.2 (axis i)) w‖≤c*wilsonChargedFactor (k+off i) := by
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul (f _) (spin_bound hw ..) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hm.le)
      (wilson_charged_factor_range _).1.le)).trans_eq (by dsimp [c]; ring)
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (trace _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold physicalVisitWord
  apply (List.norm_prod_le _).trans
  rw [List.map_ofFn,List.prod_ofFn]
  exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => spin i k)).trans_eq
    (by rw [prod_mul_distrib]; simp only [prod_const,card_univ,Fintype.card_fin,c])

private theorem loop_major_sum {n : ℕ} (off : Fin (n+2)→TorusMode) :
    (∑' k,ENNReal.ofReal (∏ i,wilsonChargedFactor (k+off i)))≤(ENNReal.ofReal wilsonAxisSum)^4 := by
  convert wilson_charged_many_visit_bound (off 0) (off 1) (fun i : Fin n => off i.succ.succ) using 2
  funext k
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,show (0 : Fin (n+1)).succ = (1 : Fin (n+2)) by ext; simp]
  apply congrArg ENNReal.ofReal; ring

private def photonMajor (L : ℝ) (p : TorusMode) : ℝ≥0∞ :=
  8*∑ s,wilsonPhotonAxisWeight (wilsonVisitedMatrix L) p s

private theorem pair_major (g : WilsonGeometry) (j j' : Fin 4) (b b' ε : Bool) (q : TorusMode) :
    ‖wickSignedAmplitude ε (pairAmplitude g j j' b b' q)‖ₑ ≤ photonMajor g.1 q := by
  let a := fun (i : Fin 4) (t : Bool) => if t then (g.2 i:ℝ) else -(g.2 i:ℝ)
  have lens (i : Fin 4) (t : Bool) : |a i t|≤2 := by
    cases t <;> simpa [a,abs_of_nonneg (zero_le_one.trans (g.2 i).2.1)] using (g.2 i).2.2
  have bound := wilson_mixed_coefficient_bound (D:=wilsonVisitedMatrix g.1)
    (fun p _ => wilson_visited_matrix_positive g.1.2.le p) q j j'
    (u:=conj (wilsonSegmentMark (q j) (a j b)))
    (v:=wilsonSegmentMark (q j') (a j' b'))
    (by rw [Complex.norm_conj]; exact wilson_segment_window (lens _ _) _)
    (wilson_segment_window (lens _ _) _)
  have raw : ‖pairAmplitude g j j' b b' q‖ₑ≤photonMajor g.1 q := by
    by_cases e : q=0
    · simp [pairAmplitude,e]
    · simpa only [photonMajor,pairAmplitude,if_neg e,←ofReal_norm_eq_enorm] using bound
  refine le_trans ?_ raw
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  cases ε <;> simp [wickSignedAmplitude,div_le_self (norm_nonneg _) (by norm_num : (1:ℝ)≤2)]

private theorem major_measurable (q : TorusMode) : Measurable (fun L : VisitDepth => photonMajor L q) := by
  by_cases z : q=0
  · simp [photonMajor,wilsonPhotonAxisWeight,z]
  by_cases hq : ‖wilsonIntegerMomentum q‖^2=0
  · simp [photonMajor,wilsonPhotonAxisWeight,wilsonVisitedMatrix,hq,z]
  have hz : 0<‖wilsonIntegerMomentum q‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
  have hf (L : VisitDepth) : wilsonVisitFactor L (‖wilsonIntegerMomentum q‖^2)=_ :=
    (if_neg L.2.ne').trans (wilson_visit_closed_form L.2 hz)
  simp only [photonMajor,wilsonPhotonAxisWeight,wilsonVisitedMatrix,if_neg z,hf,Complex.ofReal_re]
  fun_prop

private theorem cap_integral {S : Type} [MeasurableSpace S] {μ : Measure S} {d : ℝ} (hd : 0<d)
    (g : S→WilsonGeometry) (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d)) (n : ℕ) :
    (∫⁻ s,(8*wilsonVisitBudget (g s).1)^n ∂μ)<⊤ := by
  let C : ℝ := 8*312*(1+|wilsonAxisSum|)
  have major := (depth.integrable_comp_of_integrable (normalized_depth_integrable hd (-(n:ℝ)/2))).const_mul (C^n)
  have pos s : 0≤C^n*((g s).1:ℝ)^(-(n:ℝ)/2) := mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg (g s).1.2.le _)
  refine (lintegral_mono (fun s => ?_)).trans_lt ((hasFiniteIntegral_iff_ofReal (.of_forall pos)).mp major.hasFiniteIntegral)
  change (8*wilsonVisitBudget (g s).1)^n ≤ ENNReal.ofReal (C^n*((g s).1:ℝ)^(-(n:ℝ)/2))
  apply (pow_le_pow_left' (mul_le_mul_left' (wilson_budget_sharp_bounds (g s).1.2).1 8) n).trans_eq
  rw [show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_pow (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [mul_div_assoc',div_pow,div_eq_mul_inv,Real.sqrt_eq_rpow,←Real.rpow_natCast ((_:ℝ)^(1/2:ℝ)) n,
    ←Real.rpow_mul (g s).1.2.le,←Real.rpow_neg (g s).1.2.le]
  congr 2 <;> dsimp [C] <;> ring


/-- Before any Wick-sign cancellations, sum all independent photon modes
and all charged circulations of a finite family of closed loops. The
charged Fourier transfers are imposed at the actual cyclic visits, with
arbitrary photon-dependent routing offsets. Each loop has at least two
visits. Both ends of a Wick edge may lie on the same visit. -/
theorem paired_physical_loops_absolute {S : Type} [MeasurableSpace S] {μ : Measure S}
    {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w) (g : S→WilsonGeometry)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {t b : ℕ} (extra : Fin t→ℕ) (axis : (v : Fin t)→Fin (extra v+2)→Fin 4)
    (dir : (v : Fin t)→Fin (extra v+2)→Bool)
    (src dst : Fin b→(Σ v : Fin t,Fin (extra v+2))) (ε : Fin b→Bool)
    (off : (Fin b→TorusMode)→(v : Fin t)→Fin (extra v+2)→TorusMode) :
    let leg := fun (q : Fin b→TorusMode) (s : S) (i : Fin b) =>
      wickSignedAmplitude (ε i) (pairAmplitude (g s) (axis (src i).1 (src i).2)
        (axis (dst i).1 (dst i).2) (dir (src i).1 (src i).2) (dir (dst i).1 (dst i).2) (q i))
    let charged := fun q (s : S) (v : Fin t) (k : TorusMode) =>
      (physicalVisitWord m w (g s) (axis v) (dir v) (off q v) k).trace
    let keep := fun q (k : Fin t→TorusMode) => ∀ v : Σ v : Fin t,Fin (extra v+2),
      (k v.1+off q v.1 v.2)-(k v.1+off q v.1 (v.2+1))=edgeFlow src dst (fun i => wickSignedMode (ε i) (q i)) v
    let mass := fun q k s => if keep q k then (∏ v,‖charged q s v (k v)‖ₑ)*(∏ i,‖leg q s i‖ₑ) else 0
    (∑' q : Fin b→TorusMode,∑' k : Fin t→TorusMode,∫⁻ s,mass q k s ∂μ)<⊤ ∧
      (∑' q : Fin b→TorusMode,∑' k : Fin t→TorusMode,∫⁻ s,
        ENNReal.ofReal (wilsonZeroPhotonWeight m w (fun j => ((g s).2 j:ℝ)))*mass q k s ∂μ)<⊤ := by
  classical
  intro leg charged keep mass
  suffices raw : (∑' q,∑' k,∫⁻ s,mass q k s ∂μ)<⊤ by
    refine ⟨raw,?_⟩
    obtain ⟨c,C,_,bound⟩ := wilson_free_vacuum_bounds hm hw
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=C)) raw)
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum; intro q
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum; intro k
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono; intro s
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (bound (fun j => (g s).2 j) (fun j => ((g s).2 j).2)).2) _
  let C := fun v : Fin t => ENNReal.ofReal (4*((1+w)/(2*m))^(extra v+2))
  let B := (ENNReal.ofReal wilsonAxisSum)^4
  let L := fun (q : Fin b→TorusMode) (v : Fin t) (k : TorusMode) =>
    C v*ENNReal.ofReal (∏ i,wilsonChargedFactor (k+off q v i))
  let H := fun (q : Fin b→TorusMode) (s : S) => ∏ i,photonMajor (g s).1 (q i)
  have mh q : Measurable (H q) := Finset.measurable_prod _ (fun i _ => (major_measurable _).comp depth.measurable)
  have bnd q k : (∫⁻ s,(if keep q k then (∏ v,‖charged q s v (k v)‖ₑ)*(∏ i,‖leg q s i‖ₑ) else 0) ∂μ) ≤
      (∏ v,L q v (k v))*∫⁻ s,H q s ∂μ := by
    rw [←lintegral_const_mul _ (mh q)]
    apply lintegral_mono
    intro s
    dsimp only
    split
    · exact mul_le_mul' (prod_le_prod' (fun v _ => visit_word_major hm hw _ _ _ _ _))
        (prod_le_prod' (fun i _ => pair_major _ _ _ _ _ _ _))
    · exact zero_le _
  have budget q : (∑' k : Fin t→TorusMode,∏ v,L q v (k v))≤∏ v,C v*B := by
    rw [wilson_independent_sums (L q)]
    apply prod_le_prod'; intro v _
    dsimp [L]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_left' (loop_major_sum (off q v)) _
  have total : (∑' q,∫⁻ s,H q s ∂μ)<⊤ := by
    rw [←lintegral_tsum (fun q => (mh q).aemeasurable)]
    apply lt_of_le_of_lt _ (cap_integral hd g depth b)
    apply lintegral_mono
    intro s
    change (∑' q : Fin b→TorusMode,∏ i,photonMajor (g s).1 (q i))≤_
    rw [wilson_joint_visit_sum]
    unfold photonMajor
    rw [ENNReal.tsum_mul_left]
    change (8*wilsonPhotonBudget (wilsonVisitedMatrix (g s).1))^b≤(8*wilsonVisitBudget (g s).1)^b
    rw [wilson_visited_matrix_budget]
  calc
    _ ≤ ∑' q : Fin b→TorusMode,(∏ v,C v*B)*∫⁻ s,H q s ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro q
      apply (ENNReal.tsum_le_tsum (bnd q)).trans
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_right' (budget q) _
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun v _ => by dsimp [C,B]; finiteness) total

end UV.WilsonCharge
