import UV.HeatLinkMixedBounds

/-! A finite difference of a straight-link contact is an average of a
higher Gaussian mark. The transfer dependent displacement of a routed
contact moves by at most the magnitude of the changed photon momentum. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Soft
local instance instMeasurableSpaceHeatLinkMixedMark : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkMixedMark : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r n d : ℕ} {σ m C : ℝ}

def Shift (s : Q r → K) : Prop :=
  ∀ (i : Fin r) (x : K), ∃ y : K, ‖y‖≤‖x‖ ∧ ∀ q, s (q+Pi.single i x) = s q + y

def MarkBound (r n d : ℕ) (σ C : ℝ) : Prop :=
  ∀ (u : Fin d → UnitVector K) (s : Q r → K), Shift s →
    Mixed true n C (fun q k => mark σ u (k+s q))

private theorem mark_cap (hσ : 0<σ) (d : ℕ) : ∃ C : ℝ,0≤C ∧
    ∀ (u : Fin (d+1) → UnitVector K) (s : K), Cap true C (fun k => mark σ u (k+s)) := by
  obtain ⟨B,hB,HB⟩ := marked_decay d 6
  let A := B*σ^d
  have ha : 0≤A := mul_nonneg hB (pow_nonneg hσ.le _)
  let f := fun k : K => normalPacketWeight (σ • k)
  have hf : Integrable f := (integrable_comp_smul_iff volume normalPacketWeight hσ.ne').mpr
    normal_packet_weight_integrable
  refine ⟨max A (A*∫ k,f k),ha.trans (le_max_left ..),fun u s => ?_⟩
  have hb (k : K) : ‖mark σ u k‖ ≤ A*f k := by
    change _ ≤ A * ((1+‖σ • k‖)^6)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact HB _ hσ _ _
  have hm := (mark_continuous σ u).measurable.comp (measurable_id.add_const s)
  have hi := (hf.comp_add_right s).const_mul A
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun k => hb (k+s))
  refine ⟨hm, fun k => (hb (k+s)).trans ((mul_le_mul_of_nonneg_left ?_ ha).trans
    ((mul_one A).le.trans (le_max_left ..))), fun _ => ⟨hj, ?_⟩⟩
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  · refine (integral_mono hj.norm hi (fun _ => hb _)).trans ?_
    rw [integral_const_mul,integral_add_right_eq_self]
    exact le_max_right ..

theorem step_mark (hC : 0≤C) (H : MarkBound r n (d+1) σ C) (u : Fin d → UnitVector K)
    (s : Q r → K) (hs : Shift s) (i : Fin r) (x : K) :
    Mixed true n (C*‖x‖) (step i x (fun q k => mark σ u (k+s q))) := by
  obtain ⟨y,hy,he⟩ := hs i x
  by_cases hz : y=0
  · have e : step i x (fun q k => mark σ u (k+s q)) = 0 := by funext q k; simp [step,he,hz]
    rw [e]
    exact (mixed_zero ..).mono (mul_nonneg hC (norm_nonneg _))
  have hypos := norm_pos_iff.mpr hz
  let v : UnitVector K := ⟨‖y‖⁻¹ • y, by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hypos.ne']⟩
  have hnv : ‖y‖ • v.val = y := smul_inv_smul₀ hypos.ne' y
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F := fun (t : ℝ) (q : Q r) (k : K) => mark σ (Fin.cons v u) (k+(s q + t • y))
  have hm (q) : Measurable (fun z : K×ℝ => F z.2 q z.1) :=
    (mark_continuous _ _).measurable.comp (measurable_fst.add (measurable_const.add (measurable_snd.smul_const _)))
  have hF (t) : Mixed true n C (F t) := by
    apply H _ (fun q => s q + t • y)
    intro j z
    obtain ⟨a,ha,hh⟩ := hs j z
    exact ⟨a,ha,fun q => by dsimp only; rw [hh,add_right_comm]⟩
  have e : step i x (fun q k => mark σ u (k+s q)) =
      ‖y‖ • (fun q k => ∫ t,F t q k ∂μ) := by
    funext q k
    have hd (t : ℝ) : HasDerivAt (fun b : ℝ => mark σ u (k+(s q+b • y))) (‖y‖ • F t q k) t := by
      have hh := (flat_mark_derivative σ v u (k+s q) (t*‖y‖)).scomp t
        ((hasDerivAt_id t).mul_const ‖y‖)
      simpa only [F,Function.comp_def,id_eq,mul_smul,hnv,one_mul,add_assoc] using hh
    have cont : Continuous (fun t : ℝ => ‖y‖ • F t q k) :=
      continuous_const.smul ((mark_continuous _ _).comp (continuous_const.add
        (continuous_const.add (continuous_id.smul continuous_const))))
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => hd t) (cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one,integral_smul,one_smul,zero_smul,add_zero] at hh
    simp only [step,Pi.sub_apply,Pi.smul_apply,he]
    exact hh.symm
  rw [e]
  exact ((mixed_average μ F hm (ae_of_all _ hF)).scale _).mono (by rw [abs_of_nonneg hypos.le,mul_comm]; gcongr)

theorem mark_bound (r n d : ℕ) (hσ : 0<σ) :
    ∃ C : ℝ, 0≤C ∧ MarkBound r n (d+1) σ C := by
  induction n generalizing d with
  | zero =>
    obtain ⟨C,hC,H⟩ := mark_cap hσ d
    exact ⟨C,hC,fun u s _ q => H u (s q)⟩
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih d
    obtain ⟨D,hD,L⟩ := ih (d+1)
    refine ⟨C+C+D,by positivity,fun u s hs => ⟨fun q => ((H u s hs).cap q).mono (by linarith),fun i x => ?_⟩⟩
    by_cases hx : ‖x‖≤1
    · rw [w,min_eq_right hx]
      exact (step_mark hD L u s hs i x).mono (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · rw [w,min_eq_left (le_of_not_ge hx),mul_one]
      have h := H u s hs
      exact ((h.shift (Pi.single i x)).add h.neg).mono (by linarith)

end UV.HeatLinkMarks.Soft
