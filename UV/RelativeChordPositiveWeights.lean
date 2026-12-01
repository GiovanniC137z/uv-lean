import UV.RelativeChordFourierSections

/-! Positive finite averages from autocorrelations of period-cell waves.
The Fourier cutoff acts on the four-dimensional cubic reciprocal lattice. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ComplexConjugate ENNReal
open private wave_pair integral_nonzero_character from UV.RelativeChordFourierCell

def differenceModes (E : Finset TorusMode) := (E ×ˢ E).image (fun p => p.1-p.2)

def differencePairs (E : Finset TorusMode) (k : TorusMode) :=
  (E ×ˢ E).filter (fun p => p.1-p.2=k)

def differenceWeight (E : Finset TorusMode) (k : TorusMode) : ℝ := (differencePairs E k).card/(E.card:ℝ)

private theorem box_sub (d : ℝ) (u v : TorusMode) : boxMomentum d (u-v)=boxMomentum d u-boxMomentum d v := by
  unfold boxMomentum; rw [←smul_sub]; congr 1; ext i
  simp [ChargedDirichlet.modeVector]

theorem relative_chord_difference_weight (E : Finset TorusMode) (k : TorusMode) :
    0 ≤ differenceWeight E k ∧ differenceWeight E k ≤ 1 := by
  have bound : (differencePairs E k).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq eqn
      exact Prod.ext eqn (by
        have a := (Finset.mem_filter.mp hp).2
        have b := (Finset.mem_filter.mp hq).2
        exact sub_right_inj.mp (eqn ▸ a.trans b.symm))
  unfold differenceWeight
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast bound) (by positivity)⟩

private theorem diff_zero (E : Finset TorusMode) (hE : E.Nonempty) :
    0∈differenceModes E ∧ differenceWeight E 0=1 := by
  obtain ⟨v,hv⟩ := hE
  refine ⟨Finset.mem_image.mpr ⟨(v,v),Finset.mem_product.mpr ⟨hv,hv⟩,sub_self _⟩,?_⟩
  have eqn : differencePairs E 0=E.image (fun v => (v,v)) := by
    ext ⟨a,b⟩; simp [differencePairs,sub_eq_zero]; aesop
  rw [differenceWeight,eqn,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),div_self]
  exact_mod_cast (Finset.card_pos.mpr ⟨v,hv⟩).ne'

/-- The polynomial built from difference multiplicities is the square
of a single wave sum divided by the box volume and number of modes. -/
theorem relative_chord_difference_polynomial (d : ℝ) (E : Finset TorusMode) (x : OSFourSpace) :
    (∑ k∈differenceModes E, (differenceWeight E k:ℂ)*phase (boxMomentum d k) x) =
      ((E.card:ℂ)⁻¹)*((‖∑ u∈E,phase (boxMomentum d u) x‖^2:ℝ):ℂ) := by
  let P := E ×ˢ E
  let f := fun (k : TorusMode) => phase (boxMomentum d k) x
  let diff := fun p : TorusMode × TorusMode => p.1-p.2
  have sum : (∑ k∈differenceModes E, ((differencePairs E k).card:ℂ)*f k)=∑ p∈P, f (diff p) := by
    have trans := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=differenceModes E) (g:=diff)
      (fun p hp => Finset.mem_image_of_mem diff hp) (fun p => f (diff p))
    apply Eq.trans _ trans
    apply Finset.sum_congr rfl; intro k _
    calc
      _ = ∑ _p∈differencePairs E k,f k := by simp
      _ = _ := Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2.symm
  have pair (p : TorusMode × TorusMode) : f (diff p)=f p.1*conj (f p.2) := by
    rw [show diff p=p.1-p.2 from rfl]; dsimp only [f]; rw [box_sub,←wave_pair]
  calc
    _ = (E.card:ℂ)⁻¹*∑ k∈differenceModes E,((differencePairs E k).card:ℂ)*f k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      dsimp [differenceWeight,f]; push_cast; ring
    _ = _ := by
      rw [sum,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,map_sum]
      congr 1
      simp_rw [pair]; rw [Finset.sum_product,Finset.sum_mul,Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem relative_chord_difference_mass {d : ℝ} (hd : 0<d) (E : Finset TorusMode) (hE : E.Nonempty) :
    let b := boxBasis hd
    let f := fun x => ((cellSize b*(E.card:ℝ))⁻¹)*‖∑ k∈E,phase (boxMomentum d k) x‖^2
    Integrable f (cellVolume b) ∧ (∫ x,f x ∂cellVolume b)=1 := by
  intro b f
  let S := differenceModes E
  let μ := cellVolume b
  let q := boxMomentum d
  have integ (k) : Integrable (phase (q k)) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (ae_of_all _ fun x => (phase_norm _ _).le)
  have eqn x : (f x : ℂ)=((cellSize b)⁻¹:ℝ)* ∑ k∈S,(differenceWeight E k:ℂ)*phase (q k) x := by
    rw [relative_chord_difference_polynomial d E x]; dsimp [f]; push_cast; ring
  have hi : Integrable (fun x => ((f x):ℂ)) μ := by
    simp_rw [eqn]
    exact (integrable_finset_sum _ (fun k _ => (integ k).const_mul _)).const_mul _
  have realI : Integrable f μ := by simpa only [Complex.ofReal_re] using hi.re
  refine ⟨realI,?_⟩
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [eqn]
  rw [integral_const_mul,integral_finset_sum (f:=fun k x => (differenceWeight E k:ℂ)*phase (q k) x) _ (fun k _ => (integ k).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single (0:TorusMode)]
  · rw [(diff_zero E hE).2]
    have q0 : q 0=0 := by change d • ChargedDirichlet.modeVector 0=0; rw [show ChargedDirichlet.modeVector 0=0 by ext; simp [ChargedDirichlet.modeVector],smul_zero]
    simp [q0,phase,μ,cellVolume,cellSize,measureReal_def,Complex.real_smul]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (cellSize_pos b).ne')
  · intro k _ hk
    have hq : q k≠0 := by
      intro h
      have hv : ChargedDirichlet.modeVector k=0 := (smul_eq_zero.mp h).resolve_left hd.ne'
      apply hk; funext i
      have hi : (k i : ℝ)=0 := congrArg (fun v : OSFourSpace => v i) hv
      exact_mod_cast hi
    rw [integral_nonzero_character b hq (box_character_dual hd k),mul_zero]
  · intro h; exact False.elim (h (diff_zero E hE).1)

open Filter
open scoped Topology

/-- Every fixed reciprocal mode is recovered along growing symmetric
cubes. The boundary loss for shift k is controlled by its lattice height. -/
theorem relative_chord_difference_exhaustion (k : TorusMode) :
    Tendsto (fun N => differenceWeight (modeBox N) k) atTop (𝓝 1) := by
  let M := latticeHeight k
  have hk : k ∈ modeBox M := (latticeHeight_le _ _).mp le_rfl
  have lower (N : ℕ) : (modeBox N).card ≤ (differencePairs (modeBox (N+M)) k).card := by
    apply Finset.card_le_card_of_injOn (fun u => (u+k,u))
    · intro u hu
      have sum : u+k ∈ modeBox (N+M) := (mem_modeBox ..).mpr (fun i =>
        (Int.natAbs_add_le (u i) (k i)).trans (Nat.add_le_add ((mem_modeBox ..).mp hu i) ((mem_modeBox ..).mp hk i)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨sum,modeBox_mono (Nat.le_add_right N M) hu⟩,add_sub_cancel_left u k⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
  let D := fun N : ℕ => 2*((N:ℝ)+M)+1
  have dpos (N) : 0<D N := by dsimp [D]; positivity
  have dtop : Tendsto D atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N:ℝ)) _ tendsto_natCast_atTop_atTop
    intro N; dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) M]
  have ratio : Tendsto (fun N : ℕ => ((2*(N:ℝ)+1)/D N)^4) atTop (𝓝 1) := by
    have zero := dtop.const_div_atTop (2*(M:ℝ))
    have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub zero).pow 4
    convert lim using 1
    · funext N; congr 1; dsimp only [D]; field_simp; ring
    · norm_num
  apply (tendsto_add_atTop_iff_nat M).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ratio tendsto_const_nhds
  · apply Eventually.of_forall; intro N
    change _ ≤ ((differencePairs (modeBox (N+M)) k).card:ℝ)/_
    have den : ((modeBox (N+M)).card:ℝ)=(D N)^4 := by rw [modeBox_card]; push_cast; rfl
    rw [div_pow,den,div_le_div_iff_of_pos_right (pow_pos (dpos N) 4)]
    have num : ((modeBox N).card:ℝ)=(2*(N:ℝ)+1)^4 := by rw [modeBox_card]; push_cast; rfl
    rw [←num]; exact_mod_cast lower N
  · exact Eventually.of_forall fun N => (relative_chord_difference_weight _ _).2

end UV.RelativeSoft
