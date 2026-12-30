import UV.OppositeSufficient

/-! Power mass on an unequal rectangle. Finiteness forces the mass of arbitrarily thin first-coordinate strips to vanish. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

def rect (u v : ℝ) : Set (Fin 2 → ℝ) := univ.pi fun i => Ioo 0 (![u,v] i)

theorem rect_meas (u v : ℝ) : MeasurableSet (rect u v) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem mem_rect {w : Fin 2 → ℝ} :
    w∈rect u v ↔ w 0∈Ioo 0 u ∧ w 1∈Ioo 0 v := by
  rw [rect, mem_univ_pi,Fin.forall_fin_two]
  rfl

theorem rect_mono {d e : ℝ} (hu : u≤d) (hv : v≤e) : rect u v ⊆ rect d e := by
  intro w hw
  obtain ⟨h,g⟩ := mem_rect.mp hw
  exact mem_rect.mpr ⟨⟨h.1,h.2.trans_le hu⟩,⟨g.1,g.2.trans_le hv⟩⟩

theorem rect_mass (ha : 0<α) (hb : 0<β) (hu : 0<u) (hv : 0<v) :
    (∫⁻ w in rect u v,power ![α,β] w)=ENNReal.ofReal (u^α/α*(v^β/β)) := by
  let f := fun i (x : ℝ) => ENNReal.ofReal (x^(![α,β] i-1))
  have h : ∀ i, Measurable (f i) := fun i => (measurable_id.pow_const _).ennreal_ofReal
  unfold power
  rw [rect,volume_pi,Measure.restrict_pi_pi,network_lintegral_fintype_prod _ f h,
    Fin.prod_univ_two]
  change directionalEndpointMass α u * directionalEndpointMass β v = _
  rw [directionalEndpointMass_eq hu,directionalEndpointMass_eq hv,if_pos ha,
    if_pos hb,ENNReal.ofReal_mul (by positivity)]

theorem thin_strip {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (hd : 0<d) (hf : (∫⁻ w in box 1 d,g w)<⊤)
    {C : ℝ} (hc : 0<C) : ∃ r∈Ioc (0:ℝ) (1/8),r≤d ∧
      (∫⁻ w in rect (r^8) d,g w)<ENNReal.ofReal C := by
  let R := fun k : ℕ => 1/((k:ℝ)+1)
  let T := fun k => rect ((R k)^8) d
  let F := fun k => (T k).indicator g
  have hr : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr' : Tendsto (fun k => (R k)^8) atTop (𝓝 0) := by simpa using hr.pow 8
  have he (w : Fin 2 → ℝ) : Tendsto (fun k => F k w) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases h : 0<w 0
    · filter_upwards [hr'.eventually_lt_const h] with k hk
      exact (indicator_of_notMem (show w∉T k from fun hw =>
        hk.not_ge (mem_rect.mp hw).1.2.le) g).symm
    exact .of_forall fun k => (indicator_of_notMem
      (show w∉T k from fun hw => h (mem_rect.mp hw).1.1) g).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ:=volume.restrict (box 1 d))
    (F:=F) (f:=fun _ => 0) g (fun _ => hg.indicator (rect_meas _ _))
    (fun _ => .of_forall fun _ => indicator_le_self _ _ _) hf.ne (.of_forall he)
  rw [lintegral_zero] at h
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := ((h.eventually_lt_const (ENNReal.ofReal_pos.mpr hc)).and
    ((hr.eventually_lt_const hd).and ((hr'.eventually_lt_const hd).and
      (hr.eventually_lt_const (by norm_num : (0:ℝ)<1/8))))).exists
  have hs : T k ⊆ box 1 d := by
    intro w hw
    apply mem_box.mpr
    have hw' := mem_rect.mp (rect_mono h₂.le le_rfl hw)
    exact Fin.forall_fin_two.mpr hw'
  refine ⟨R k,⟨by unfold R;positivity,h₃.le⟩,h₁.le,?_⟩
  unfold F at hk
  rw [lintegral_indicator (rect_meas _ _),Measure.restrict_restrict_of_subset hs] at hk
  exact hk

end UV.OppositeShifts
