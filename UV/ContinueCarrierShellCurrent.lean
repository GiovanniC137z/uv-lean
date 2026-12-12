import UV.ContinueCarrierContinuumBound

/-! Mass-shell current on the continuum Wick law.  The kernel here is
specified before the matching is chosen.  In particular the two time
exponentials at each vertex are independent.  Only on the support
of the law do they combine to give Euclidean damping on every edge. -/

noncomputable section
open MeasureTheory Set UV.SectorPlane
open scoped ENNReal Matrix.Norms.L2Operator

namespace UV.FermionWick

variable {ν ι : Type} {V : Type*} [NormedAddCommGroup V]

def legOrbit (a b : ν→ι) (j : ν × Bool) : ι := if j.2 then a j.1 else b j.1

def legPhase (band : ι→Bool) (t : ν→ℝ) (m : ℝ) (P : LegSpace ν) (x : Slot ν ι) : ℂ :=
  Real.exp ((if x.create = band x.orbital then 1 else -1) *
    FurtherOptical.energy m (P (x.vertex,x.create)) * t x.vertex)

variable [Fintype ν]

def sourceKernel (diamond : Plane V) (m ℓ : ℝ) (N : ℕ)
    (isDensity : ν→Bool) (u : ν→UnitVector Spatial) (band : ι→Bool) (row : ι→Fin 4)
    (a b : ν→ι) (t : ν→ℝ) (χ : (ν→Spatial)→ℂ) (P : LegSpace ν) : ℂ :=
  (∏ i, legPhase band t m P ⟨i,true,a i⟩ * legPhase band t m P ⟨i,false,b i⟩) *
    χ (fun i => P (i,true)-P (i,false)) *
    ∏ i, physicalSource diamond m ℓ N isDensity u (band ∘ legOrbit a b) P (row ∘ legOrbit a b)
      i (i,true) (i,false)

variable [DecidableEq ι]

omit [Fintype ν] in
theorem vanished_box (μ : Measure Spatial) (band : ι→Bool)
    (es : List (Edge (Slot ν ι))) (hz : amplitude (seaCovariance band 0 0) es = 0)
    (r : LegBox ν) : amplitude (boxCov μ band r) es = 0 := by
  obtain ⟨e,he,h⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨e,he,?_⟩
  rw [edgeWeight,boxCov,← mul_assoc,← edgeWeight,h,zero_mul]

theorem contracted_phases (band : ι→Bool) (t : ν→ℝ) (m : ℝ)
    (vs : List ν) (nd : vs.Nodup) (covers : ∀i:ν, i∈vs)
    (times : vs.Pairwise (fun i j => t j<t i)) (a b : ν→ι)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b))
    (hne : amplitude (seaCovariance band 0 0) es ≠ 0)
    (σ : Equiv.Perm ν) (hσ : ∀ e∈es, σ (select true e).vertex=(select false e).vertex)
    (p : ν→Spatial) :
    amplitude (seaCovariance band 0 0) es *
      (∏ i, legPhase band t m (legPair σ p) ⟨i,true,a i⟩ *
        legPhase band t m (legPair σ p) ⟨i,false,b i⟩) = timeFactor es t m p := by
  rw [← matching_product vs nd covers a b es he (legPhase band t m (legPair σ p)),
      amplitude,← List.prod_map_mul,timeFactor]
  congr 1
  apply List.map_congr_left
  intro e hem
  obtain ⟨hm,hx,hy⟩ := nonzero_edge band 0 0 es hne e hem
  have opp : e.first.create ≠ e.second.create := hy.symm ▸ hx
  have ht := matching_edges_ordered _ _ _ (ordered_source t a b times) he e hem
  have hpair : legPair σ p (e.first.vertex,e.first.create) = p (select true e).vertex ∧
      legPair σ p (e.second.vertex,e.second.create) = p (select true e).vertex := by
    have hh := hσ e hem
    cases h₁ : e.first.create <;> cases h₂ : e.second.create <;> simp [select,h₁,h₂] at hh opp
    · simp [legPair,select,h₁,← hh]
    · simp [legPair,select,h₁,← hh]
  have hy' : e.second.create = band e.second.orbital := hm ▸ hy
  rw [edgeWeight,seaCovariance,if_pos ⟨hm,hx,hy⟩,legPhase,legPhase,hpair.1,hpair.2,
    if_neg hx,if_pos hy',abs_of_pos (sub_pos.mpr ht)]
  simp only [Pi.zero_apply,neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,mul_one]
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

theorem contracted_source (diamond : Plane V) (m ℓ : ℝ) (N : ℕ)
    (isDensity : ν→Bool) (u : ν→UnitVector Spatial) (band : ι→Bool) (row : ι→Fin 4)
    (vs : List ν) (nd : vs.Nodup) (covers : ∀i:ν, i∈vs) (t : ν→ℝ)
    (times : vs.Pairwise (fun i j => t j<t i)) (a b : ν→ι)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b))
    (hne : amplitude (seaCovariance band 0 0) es ≠ 0)
    (σ : Equiv.Perm ν) (hσ : ∀ e∈es, σ (select true e).vertex=(select false e).vertex)
    (hab : ∀ i, b (σ i)=a i) (χ : (ν→Spatial)→ℂ) (p : ν→Spatial) :
    amplitude (seaCovariance band 0 0) es *
      sourceKernel diamond m ℓ N isDensity u band row a b t χ (legPair σ p) =
    spinTime σ es t m p isDensity u (band ∘ a) (row ∘ a) * χ (transfers σ p) *
      onShellRims diamond σ (band ∘ a) m ℓ N p := by
  have hb (i : ν) : b i = a (σ.symm i) := by simpa using hab (σ.symm i)
  rw [sourceKernel,← mul_assoc,← mul_assoc,contracted_phases band t m vs nd covers times a b es he hne σ hσ,
    spinTime,onShellRims]
  simp only [physicalSource,physicalSpin,legOrbit,legPair,Function.comp_apply,if_true,Bool.false_eq_true,
    if_false,hb,Finset.prod_mul_distrib]
  unfold transfers
  ring

variable {T : Type*} [MeasurableSpace T]

omit [Fintype ν] [DecidableEq ι] in
private theorem legPhase_measurable {m : ℝ} (band : ι→Bool)
    (t : T→ν→ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (x : Slot ν ι) :
    Measurable (fun z : T × LegSpace ν => legPhase band (t z.1) m z.2 x) := by
  unfold legPhase FurtherOptical.energy
  have htx : Measurable (fun z : T × LegSpace ν => t z.1 x.vertex) := (ht _).comp measurable_fst
  fun_prop

omit [Fintype ν] [DecidableEq ι] in
private theorem legSpin_measurable {m : ℝ} (hm : 0<m) (isDensity : ν→Bool) (u : ν→UnitVector Spatial)
    (d : ι→Bool) (e : ι→Fin 4) (i : ν) (j k : ι)
    (p : T→ι→Spatial) (hp : ∀i,Measurable (fun z=>p z i)) :
    Measurable (fun z => physicalSpin m isDensity u d (p z) e i j k) := by
  letI : MeasurableSpace DiracMatrix := borel _
  letI : BorelSpace DiracMatrix := ⟨rfl⟩
  have hc := (FurtherOptical.coefficients_continuous (τ:=0) hm).measurable
  have hD : Measurable diracSlash := by unfold diracSlash; fun_prop
  have hB (x : ι) : Measurable (fun z => seaEnergyBand (d x) m (p z x)) := by
    unfold seaEnergyBand FurtherOptical.projector
    split_ifs <;> fun_prop (disch := exact hD.comp (hc.comp (hp x)))
  exact ((Matrix.entryLinearMap ℂ ℂ (e j) (e k)).toContinuousLinearMap.continuous.measurable).comp
    (((hB j).mul_const (chargeMatrix (isDensity i) (u i))).mul (hB k))

omit [Fintype ν] [DecidableEq ι] in
private theorem legSource_measurable (diamond : Plane V)
    {m : ℝ} (hm : 0<m) (ℓ : ℝ) (N : ℕ) (isDensity : ν→Bool) (u : ν→UnitVector Spatial)
    (d : ι→Bool) (e : ι→Fin 4) (i : ν) (j k : ι)
    (p : T→ι→Spatial) (hp : ∀x,Measurable (fun z=>p z x)) :
    Measurable (fun z => physicalSource diamond m ℓ N isDensity u d (p z) e i j k) := by
  have h1 := legSpin_measurable hm isDensity u d e i j k p hp
  have h2 := (measurable_rim diamond (signedRim diamond (d j)) (d k != d j) m ℓ N).comp
    ((hp k).prodMk (hp j))
  exact h1.mul h2

omit [DecidableEq ι] in
theorem shell_kernel_measurable (diamond : Plane V)
    {m : ℝ} (hm : 0<m) (ℓ : ℝ) (N : ℕ) (isDensity : ν→Bool) (u : ν→UnitVector Spatial)
    (band : ι→Bool) (row : ι→Fin 4) (a b : ν→ι) (t : T→ν→ℝ) (ht : ∀ i, Measurable (fun x => t x i))
    (χ : T→(ν→Spatial)→ℂ) (hχ : Measurable (Function.uncurry χ)) :
    Measurable (fun z : T × LegSpace ν => sourceKernel diamond m ℓ N isDensity u band row a b
      (t z.1) (χ z.1) z.2) := by
  have hq : Measurable (fun z : T × LegSpace ν => fun i => z.2 (i,true) - z.2 (i,false)) := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.sub ((measurable_pi_apply _).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_snd)
  unfold sourceKernel
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact Finset.measurable_prod _ (fun i _ => (legPhase_measurable (m:=m) band t ht ⟨i,true,a i⟩).mul
      (legPhase_measurable (m:=m) band t ht ⟨i,false,b i⟩))
  · exact hχ.comp (measurable_fst.prodMk hq)
  apply Finset.measurable_prod
  intro i _
  exact (legSource_measurable diamond hm ℓ N isDensity u (band ∘ legOrbit a b) (row ∘ legOrbit a b)
    i (i,true) (i,false) (T:=T × LegSpace ν) Prod.snd
    (fun j => (measurable_pi_apply j).comp measurable_snd))

omit [DecidableEq ι] [Fintype ν] in
private theorem shell_time_norm (es : List (Edge (Slot ν ι))) (h : ∀e∈es, e.sign=1 ∨ e.sign= -1)
    (tm : ν→ℝ) {m : ℝ} (hm : 0<m) (p : ν→Spatial) : ‖timeFactor es tm m p‖≤1 := by
  induction es with
  | nil => simp [timeFactor]
  | cons e es ih =>
    have he : ‖(e.sign:ℂ)‖=1 := by rcases h e (List.mem_cons_self ..) with H|H <;> simp [H]
    have hd := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (FurtherOptical.energy_pos hm (p (select true e).vertex)).le)
      (abs_nonneg (tm e.first.vertex-tm e.second.vertex)))
    change ‖(_*_)*timeFactor es tm m p‖ ≤ 1
    rw [norm_mul,norm_mul,he,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hd (ih (fun e he => h e (List.mem_cons_of_mem _ he))) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)

omit [DecidableEq ι] in
theorem shell_spin_norm (σ : Equiv.Perm ν) (es : List (Edge (Slot ν ι)))
    (h : ∀e∈es, e.sign=1 ∨ e.sign= -1) (tm : ν→ℝ) {m : ℝ} (hm : 0<m) (p : ν→Spatial)
    (isDensity : ν→Bool) (u : ν→UnitVector Spatial) (bands : ν→Bool) (row : ν→Fin 4) :
    ‖spinTime σ es tm m p isDensity u bands row‖ ≤ 1 := by
  rw [spinTime,norm_mul,norm_prod]
  apply (mul_le_mul (shell_time_norm es h tm hm p) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => physicalSpin_bound hm isDensity u bands p row i i (σ.symm i)))
    (by positivity) zero_le_one).trans_eq (one_mul _)

end UV.FermionWick
