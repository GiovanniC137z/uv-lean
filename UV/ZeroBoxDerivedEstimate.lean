import UV.ZeroBoxDerivedLinear

/-! Every coefficient of the labelled closed source is an expression
in the graph calculus, with its own bounded measurable interpolation
weight. Both affine routing and the required insertion identities
are conclusions. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
  (u : Kind L) (H : RootedHopping ι) (m : ℝ)

theorem factor_meas (a : Multiset L) (l : Word L) :
    Measurable (fun s : Aux L => factor u (lapse s) a l) := by
  unfold factor
  split_ifs <;> first | exact measurable_const | exact Complex.measurable_ofReal.comp lapse_meas

theorem factor_norm (a : Multiset L) (l : Word L) (s : Aux L) :
    ‖factor u (lapse s) a l‖ ≤ 1 := by
  have h : ‖(lapse s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact lapse_abs s
  unfold factor
  split_ifs <;> first | exact h | simp

theorem bill_meas (l : Word L) : Measurable (fun s : Aux L => bill u (lapse s) l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact (factor_meas u a l).mul ih

theorem bill_norm (l : Word L) (s : Aux L) : ‖bill u (lapse s) l‖≤1 := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    rw [bill,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm u a l s)).trans ih

variable [DecidableEq L] [Fintype L]

theorem expression_atom {l : Word L} {b} (h : Valid l b) :
    Expression H m lapse (kernel H m u l) := by
  by_cases hz : ∃ r,bill u r l≠0
  · obtain ⟨r,hr⟩ := hz
    obtain ⟨w,hw,he⟩ := route_closed u H m h hr
    have hh : kernel H m u l=fun z x => bill u (lapse z.1) l •
        ctLoop H m (lapse ∘ Prod.fst) w.close z x := by
      funext z x
      rcases z with ⟨s,q⟩
      rw [kernel,raw,Matrix.trace_smul,←he,CTChain.trace]
      rfl
    rw [hh]
    exact .weight _ (bill_meas u l) ⟨1,bill_norm u l⟩ (.word _ (close_ok hw))
  push Not at hz
  have hh : kernel H m u l=fun _ _ => 0 := by
    funext z x
    simp [kernel,raw,hz]
  rw [hh]
  exact .zero

omit [Fintype L] in
theorem expression_neg {F : CTField (Args L) ℂ} (h : Expression H m lapse F) :
    Expression H m lapse (-F) := by
  have he : -F=fun z x => (-1:ℂ) • F z x := by
    funext z x
    simp
  rw [he]
  exact .weight _ measurable_const ⟨1,fun _ => by simp⟩ h

theorem expression (us : List L) : Expression H m lapse (closed H m u us) :=
  (uses_mixed us).lift (Expression H m lapse)
    (fun h g => Expression.add h g) (fun h => expression_neg _ _ h)
    (kernel H m u) (fun _ h => expression_atom u H m h)

variable [Nonempty ι]

theorem source_vertex (hm : 0<m) (μ : Measure (Aux L)) [IsProbabilityMeasure μ]
    {us : List L} {k : L → Role} (hn : us.Nodup) (h : Incident u us k) :
    Vertex H m k (imageSum μ (closed H m u us)) (total μ (closed H m u us)) :=
  actual_vertex hm μ lapse_meas lapse_abs (expression u H m us) (assembled H m u hn h)

end UV.BoxLimit.Source
