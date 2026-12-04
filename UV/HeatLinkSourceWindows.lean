import UV.HeatLinkSourceRadial

/-! Simultaneous short charged and photon durations for the Fourier coefficients
of the straight chords. The inequalities compare nonnegative integrable densities. -/
noncomputable section
open Classical MeasureTheory Real Set Finset UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def sliceMask (W : G.Modes b→ℝ) (E : Finset (Fin G.photons)) (δ : Fin G.photons→ℝ) (z : G.Modes b) :=
  W z*∏ i∈E,window (δ i) (z.1 i)

private theorem slice_bounds {W : G.Modes b→ℝ} (hW : ∀ z,W z∈Icc (0:ℝ) 1)
    {E : Finset (Fin G.photons)} {δ : Fin G.photons→ℝ} (hδ : ∀ i∈E,0≤δ i) (z) :
    sliceMask W E δ z∈Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (hW z).1 (prod_nonneg fun i hi => (window_bounds (hδ i hi) _).1)
  · apply (mul_le_of_le_one_left (prod_nonneg fun i hi => (window_bounds (hδ i hi) _).1) (hW z).2).trans
    exact prod_le_one (fun i hi => (window_bounds (hδ i hi) _).1)
      (fun i _ => sub_le_self _ (exp_pos _).le)

def slicedDensity (m α : ℝ) (u : ℝ→ℝ) (E : Finset (Fin G.photons)) (δ : Fin G.photons→ℝ)
    (W : G.Modes b→ℝ) (r : ℝ) :=
  tiltedDensity b m α 0 u r * D.mass (sliceMask W E δ) m (sqrt (r^α)) r

private theorem slice_compare {m α : ℝ} (hm : 0<m) {W : G.Modes b→ℝ} (hW : ∀ z,W z∈Icc (0:ℝ) 1)
    {E : Finset (Fin G.photons)} {δ : Fin G.photons→ℝ} (hδ : ∀ i∈E,0≤δ i) (r : ℝ) (hr : 0<r) :
    D.mass (sliceMask W E δ) m (sqrt (r^α)) r ≤ slicedMass D.routing m α E δ W r := by
  let σ := sqrt (r^α)
  have hs : 0<σ := sqrt_pos.mpr (rpow_pos_of_pos hr α)
  have H := slice_bounds hW hδ
  have S := (D.masked_sum hm hs hr (fun z => (H z).1) (fun z => (H z).2)).1
  obtain ⟨_,_,bound⟩ := routed_graph_absolute b hm G
  have S' := (bound D.routing σ r hs hr).1
  let a := fun z : G.Modes b => sliceMask W E δ z*‖D.routing.term m σ r z‖
  have T : Summable a := S'.of_nonneg_of_le (fun z => mul_nonneg (H z).1 (norm_nonneg _))
    (fun z => mul_le_of_le_one_left (norm_nonneg _) (H z).2)
  have eq z : a z = W z*restrictedMass D.routing m σ r E δ z := by unfold a sliceMask restrictedMass; ring
  exact (S.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (D.amplitude_le hs hr.le m z) (H z).1) T).trans_eq (tsum_congr eq)

private theorem integral_compare {m α d : ℝ} (hm : 0<m) (hd : 1<d) (J : Charge)
    {W : G.Modes b→ℝ} (hW : ∀ z,W z∈Icc (0:ℝ) 1)
    {E : Finset (Fin G.photons)} {δ : Fin G.photons→ℝ} (hδ : ∀ i∈E,0≤δ i)
    (hi : IntegrableOn (fun r => tiltedDensity b m α 0 (lowest hd J).u r *
      slicedMass D.routing m α E δ W r) (Ioc 0 1)) (η : ℝ) :
    let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
    IntegrableOn (D.slicedDensity m α (lowest hd J).u E δ W) (Ioc 0 1) ∧
    (∫ r in S,D.slicedDensity m α (lowest hd J).u E δ W r) ≤
    ∫ r in S,tiltedDensity b m α 0 (lowest hd J).u r*slicedMass D.routing m α E δ W r := by
  intro S
  let s := lowest hd J
  let arg := fun r : ℝ => if 0<r then r else 1
  have mr : Measurable arg := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have pr (r) : 0<arg r := by dsimp only [arg]; split <;> positivity
  have H := slice_bounds hW hδ
  have mF := D.measurable_mask hm (continuous_sqrt.measurable.comp (mr.pow_const α))
    (fun r => sqrt_pos.mpr (rpow_pos_of_pos (pr r) α)) mr pr (fun z => (H z).1) (fun z => (H z).2)
  have mZ : Measurable (powerLog b m α) := (radialVacuumLog_measurable b m 1).comp (measurable_id.pow_const α)
  have mT : AEStronglyMeasurable (D.slicedDensity m α s.u E δ W) (volume.restrict (Ioc 0 1)) := by
    apply (((s.continuous.measurable.pow_const 2).mul (Real.measurable_exp.comp mZ)).mul mF).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [slicedDensity,tiltedDensity,arg,hr.1]
  have hn (r) : 0≤tiltedDensity b m α 0 s.u r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have bound (r) (hr : 0<r) := mul_le_mul_of_nonneg_left (D.slice_compare (α:=α) hm hW hδ r hr) (hn r)
  have I : IntegrableOn (D.slicedDensity m α s.u E δ W) (Ioc 0 1) := hi.mono' mT (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (show 0≤D.slicedDensity m α s.u E δ W r from
      mul_nonneg (hn r) (tsum_nonneg (fun z => mul_nonneg (H z).1 (norm_nonneg _))))]
    exact bound r hr.1)
  exact ⟨I,setIntegral_mono_on (I.mono_set inter_subset_left) (hi.mono_set inter_subset_left)
    (measurableSet_Ioc.inter (measurableSet_lt (measurable_id.pow_const α) measurable_const)) (fun r hr => bound r hr.1.1)⟩

theorem short_durations {d m α c : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α)
    (margin : 2*α<d-1) (hc : 0<c) (hc' : c<2*charge J/(d-1)) {l : ℕ}
    (internal : Fin l→InternalLine G) (M : ℝ) :
    ∃ B C : ℝ, 0≤B ∧ 0≤C ∧ ∀ E δ, (∀ i∈E, 0≤δ i) → ∀ K : ℝ, 0≤K → ∀ η : ℝ, 0<η → η≤1 →
      let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
      let u := (lowest hd J).u
      (∫ r in S,D.slicedDensity m α u E δ (hardInternal internal K) r) ≤
        B*(1+K)^(-M)*exp (-c*η^(-(d-1)/α))*(∏ i∈E,δ i) ∧
      (∫ r in S,D.slicedDensity m α u E δ (fun _ => 1) r) ≤ C*exp (-c*η^(-(d-1)/α))*(∏ i∈E,δ i) := by
  let s := lowest hd J
  have hq := zero_lt_one.trans_le (charge_ge_one J)
  obtain ⟨B,hB,tB⟩ := simultaneous_internal_tail D.routing D.controlled hm hα hd hq s.u s.gradient
    s.continuous.continuousOn s.zero s.positive s.first s.second margin hc hc' internal M
  obtain ⟨C,hC,tC⟩ := sliced_depth D.routing hm hα hd hq s.u s.gradient s.continuous.continuousOn
    s.zero s.positive s.first s.second margin hc hc' 0
  refine ⟨B,C,hB,hC,?_⟩
  intro E δ hδ K hK η hη hη1 S u
  have hW (z : G.Modes b) : hardInternal internal K z∈Icc (0:ℝ) 1 := by
    unfold hardInternal; split <;> simp
  have h1 (z : G.Modes b) : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have major {W : G.Modes b→ℝ} (h : ∀ z,W z∈Icc (0:ℝ) 1) :=
    tC E δ hδ W (fun z => (h z).1) (fun z => by simpa only [photonMoment,pow_zero,prod_const_one] using (h z).2)
  exact ⟨(D.integral_compare hm hd J hW hδ (major hW).1 η).2.trans (tB E δ hδ K hK η hη hη1),
    (D.integral_compare hm hd J h1 hδ (major h1).1 η).2.trans ((major h1).2 η hη hη1)⟩

end UV.HeatLinkMarks.ChordGraph
