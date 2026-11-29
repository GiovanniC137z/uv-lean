import UV.ContinueTwoBandFourierCarrierVertices

/-! Exact finite-width carrier integral obtained from actual slab vertex
times. Integrating the base after the independent-duration substitution
produces the return-path clipping fraction, including paths that do not fit. -/

noncomputable section
open MeasureTheory Set

namespace UV.SectorPlane

def twoBandCarrierDurations {n : ℕ} (t : ℝ) (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  Fin.snoc (α := fun _ => ℝ) v t j.succ-v j

private theorem carrier_last {n : ℕ} (t : ℝ) (u : Fin (n+1) → ℝ) :
    twoBandCarrierVertices _ t u (Fin.last n) = t-u (Fin.last n) := by
  induction n with
  | zero => simp [twoBandCarrierVertices,Fin.last_zero]
  | succ n ih => exact ih (fun j => u j.succ)

private theorem vertex_diff {n : ℕ} (t : ℝ) (u : Fin (n+1) → ℝ) (j : Fin n) :
    twoBandCarrierVertices _ t u j.succ = twoBandCarrierVertices _ t u j.castSucc + u j.castSucc := by
  let d := fun i => (u i,(0:Spatial))
  have h := congrArg Prod.fst (OrderedTwoBandPath.return_vertex_succ d j.castSucc.succ)
  change (OrderedTwoBandPath.returnPath d).time (j.val+1+1) = (OrderedTwoBandPath.returnPath d).time (j.val+1) + u j.castSucc at h
  have he (k : Fin (n+1)) := twoBand_carrier_vertex_return t d k
  change ∀ k : Fin (n+1), twoBandCarrierVertices _ t u k = t+(OrderedTwoBandPath.returnPath d).time (k.val+1) at he
  simp only [he,Fin.coe_castSucc,Fin.val_succ]
  rw [h,add_assoc]

theorem twoBand_carrier_durations_inverse {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    twoBandCarrierDurations t (twoBandCarrierVertices n t u) = u := by
  funext j
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [twoBandCarrierDurations,carrier_last]
    · change Fin.snoc (α := fun _ => ℝ) (twoBandCarrierVertices _ t u) t i.castSucc.succ - twoBandCarrierVertices _ t u i.castSucc = u i.castSucc
      rw [Fin.succ_castSucc,Fin.snoc_castSucc,vertex_diff,add_sub_cancel_left]

private theorem duration_measurable {n : ℕ} (t : ℝ) : Measurable (twoBandCarrierDurations (n := n) t) := by
  apply measurable_pi_lambda; intro i
  apply Measurable.sub _ (measurable_pi_apply i)
  generalize i.succ = j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [measurable_const]
  · simpa using (measurable_pi_apply k : Measurable (fun v : Fin n → ℝ => v k))

theorem twoBand_slab_duration_integral {n : ℕ} {T : ℝ} (hT : 0 < T) (z : Fin n → Spatial)
    {F : (Fin n → ℝ) → ℂ} (hF : Measurable F) (hi : Integrable F) :
    (∫ t in Icc (-T/2) (T/2), ∫ v in Set.univ.pi (fun _ : Fin n => Icc (-T/2) (T/2)),
      F (twoBandCarrierDurations t v)) =
      ∫ u, ((T * orderedHopReturnSlabFraction T (fun j => (u j,z j)) : ℝ) : ℂ) * F u := by
  classical
  let D := Icc (-T/2) (T/2)
  let S := Set.univ.pi (fun _ : Fin n => D)
  let d := fun (u : Fin n → ℝ) j => (u j,z j)
  let pos := fun (u : Fin n → ℝ) (j : Fin (n+1)) => (OrderedTwoBandPath.returnPath (d u)).time j
  let H := fun (t : ℝ) (u : Fin n → ℝ) => if ∀ j, t+pos u j ∈ D then F u else 0
  have hs : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hd : Continuous d := by unfold d; fun_prop
  have hpos (j : Fin (n+1)) : Continuous (fun u => pos u j) := (OrderedTwoBandPath.continuous_return_time j).comp hd
  have hmem : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.1+pos p.2 j ∈ D} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j : Fin (n+1) => measurableSet_Icc.preimage
      (measurable_fst.add ((hpos j).measurable.comp measurable_snd)))
  have hcoin (t : ℝ) (u : Fin n → ℝ) (ht : t ∈ D) : (∀ j, t+pos u j ∈ D) ↔ twoBandCarrierVertices n t u ∈ S := by
    have h := twoBand_return_origin_window T t (d u)
    change (t ∈ D ∧ ∀ j, t+pos u j ∈ D) ↔ t ∈ D ∧ ∀ j, twoBandCarrierVertices n t u j ∈ D at h
    simpa [ht,S,Set.mem_pi] using h
  have hfwd (t : ℝ) (ht : t ∈ D) : (∫ v in S,F (twoBandCarrierDurations t v)) = ∫ u,H t u := by
    have h := twoBand_carrier_vertices_preserving n t
    let f := S.indicator (fun v => F (twoBandCarrierDurations t v))
    have hf : Measurable f := (hF.comp (duration_measurable t)).indicator hs
    have he := integral_map h.measurable.aemeasurable (hf.aestronglyMeasurable (μ := volume.map _))
    rw [h.map_eq] at he
    rw [←integral_indicator hs]
    refine he.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
    simp only [f,Set.indicator,H,twoBand_carrier_durations_inverse,hcoin t u ht]
  let μ := (volume : Measure ℝ).restrict D
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hI : Integrable (Function.uncurry H) (μ.prod volume) := by
    apply (hi.norm.comp_snd μ).mono' (Measurable.ite hmem (hF.comp measurable_snd) measurable_const).aestronglyMeasurable
    apply ae_of_all; intro p
    change ‖if _ then F p.2 else 0‖ ≤ ‖F p.2‖
    split_ifs <;> simp
  calc
    _ = ∫ t, ∫ u, H t u ∂volume ∂μ := integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => hfwd t ht))
    _ = ∫ u, ∫ t, H t u ∂μ := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae; apply ae_of_all; intro u
      let O := orderedHopSlabOrigins T (pos u)
      have ho : MeasurableSet O := by rw [show O = _ from orderedHop_slab_origins_eq T (pos u)]; exact measurableSet_Icc
      have hset : ∀ t ∈ D, H t u = O.indicator (fun _ => F u) t := by
        intro t ht
        change (if ∀ j, t+pos u j ∈ D then F u else 0) = (if t ∈ O then F u else 0)
        have he : t ∈ O ↔ ∀ j, t+pos u j ∈ D := and_iff_right ht
        simp only [he]
      change (∫ t in D, H t u) = _
      rw [setIntegral_congr_fun measurableSet_Icc hset,integral_indicator ho,Measure.restrict_restrict ho,
        show O ∩ D = O from Set.inter_eq_left.mpr fun _ h => h.1,integral_const]
      have hr := orderedHop_slab_fraction_eq_volume T (pos u)
      change volume.real O/T = orderedHopReturnSlabFraction T (d u) at hr
      have hc := (div_eq_iff (ne_of_gt hT)).mp hr
      simp [hc,Complex.real_smul,mul_comm,d]

end UV.SectorPlane
