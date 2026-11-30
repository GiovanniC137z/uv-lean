import UV.OpenRadiativeEndpoint
import UV.ContinuationVectorialPole

/-! The real-photon cut at positive radial momentum lies away from the
incoming rest pole. Take the prescribed displacement at the quadratic
mass shell before projecting onto the positive rest band. -/
noncomputable section
open UV.SectorPlane UV.Carrier Real Filter MeasureTheory
open scoped Topology
namespace UV.OpenRadiativeCut

theorem character_pole_squares {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) (h : Height) (D : ℝ) :
    let z := quotientCharacterEquiv (diamond.poleInverse ε h D)
    ‖z.1‖^2=(D^2+(h:ℝ)^2)⁻¹ ∧ ‖z.2‖^2=(D^2+(h:ℝ)^2)⁻¹ := by
  intro z
  let c : ℂ := (D:ℂ)+Complex.I*((diamond.eta ε*(h:ℝ):ℝ):ℂ)
  have v : ‖c‖^2=D^2+(h:ℝ)^2 := by
    have cr : c.re=D := by simp [c]
    have ci : c.im=diamond.eta ε*(h:ℝ) := by simp [c]
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,cr,ci,←sq,←sq,mul_pow,diamond.eta_sq,one_mul]
  have eq : z = (c⁻¹,star (c⁻¹)) := by simp [z,diamond.pole_inverse_complex,directed,c]
  rw [eq]
  simp only [norm_star,norm_inv,inv_pow,v,and_self]

/-- Both characters have the same squared projected inverse and boundary
limit, with the original mass-squared pole and fixed geometric pole unit. -/
theorem projected_pole_limit {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) {m r : ℝ} (hm : 0<m) (hr : 0<r) (h : ℕ → Height)
    (hlim : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0)) :
    let w := E m r+r
    let z := fun n => quotientCharacterEquiv (diamond.poleInverse ε (h n) (w^2-m^2))
    let W := fun n => (w+m)^2 * ‖(z n).1‖^2
    (∀ n, W n=(w+m)^2 * ‖(z n).2‖^2 ∧ W n ≤ ((w-m)^2)⁻¹) ∧
      Tendsto W atTop (𝓝 (((w-m)^2)⁻¹)) := by
  intro w z W
  have e2 : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
  have ep : 0≤E m r := sqrt_nonneg _
  have hw : m<w := by dsimp [w]; nlinarith [sq_nonneg r]
  have hwm := sub_pos.mpr hw
  have hwp := add_pos (hm.trans hw) hm
  have fact : w^2-m^2=(w-m)*(w+m) := by ring
  have hgap : 0<w^2-m^2 := fact ▸ mul_pos hwm hwp
  have clear : (w+m)^2*((w^2-m^2)^2)⁻¹=((w-m)^2)⁻¹ := by
    rw [fact,mul_pow,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ (pow_pos hwp 2).ne',one_mul]
  have weight (n : ℕ) : W n=(w+m)^2*(((w^2-m^2)^2+(h n:ℝ)^2)⁻¹) :=
    congrArg ((w+m)^2*·) (character_pole_squares diamond ε (h n) _).1
  constructor
  · intro n
    have h2 := (character_pole_squares diamond ε (h n) (w^2-m^2)).2
    refine ⟨(weight n).trans (congrArg ((w+m)^2*·) h2).symm, ?_⟩
    rw [weight,←clear]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hgap)
      (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)
  · have lim := ((tendsto_const_nhds (x := (w^2-m^2)^2)).add (hlim.pow 2))
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at lim
    rw [←clear]
    exact ((lim.inv₀ (sq_pos_of_pos hgap).ne').const_mul ((w+m)^2)).congr (fun n => (weight n).symm)

/-- Squared real-photon density at finite height, using the first character
of the vectorial charged denominator. The other character gives the same weight. -/
def heightDensity {V : Type*} [NormedAddCommGroup V] (diamond : Plane V) (ε : Evolution)
    (h : Height) (e m r : ℝ) :=
  let w := E m r+r
  e^2/(4*π^2) * (r*(E m r-m)/E m r) *
    ((w+m)^2 * ‖(quotientCharacterEquiv (diamond.poleInverse ε h (w^2-m^2))).1‖^2)

private theorem height_measurable {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) (h : Height) (e m : ℝ) : Measurable (heightDensity diamond ε h e m) := by
  have eq : heightDensity diamond ε h e m = fun r =>
      e^2/(4*π^2)*(r*(E m r-m)/E m r)*((E m r+r+m)^2*
        ((((E m r+r)^2-m^2)^2+(h:ℝ)^2)⁻¹)) := by
    funext r
    dsimp only [heightDensity]
    rw [(character_pole_squares diamond ε h _).1]
  rw [eq]
  unfold E
  fun_prop

/-- With any radial test weight integrable against the cut density, the original
quadratic pole height can be removed inside the measured cut integral. -/
theorem smeared_cut_boundary {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) {m : ℝ} (hm : 0<m) (e : ℝ) (h : ℕ → Height)
    (hl : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0)) (p : ℝ → ℝ) (hp : Measurable p)
    (hi : MeasureTheory.IntegrableOn (fun r => density e m r*p r) (Set.Ioi 0)) :
    Tendsto (fun n => ∫ r in Set.Ioi 0, heightDensity diamond ε (h n) e m r*p r)
      atTop (𝓝 (∫ r in Set.Ioi 0, density e m r*p r)) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))
  have hpos : ∀ᵐ r : ℝ ∂μ, 0<r := MeasureTheory.ae_restrict_mem measurableSet_Ioi
  let c (r : ℝ) := e^2/(4*π^2)*(r*(E m r-m)/E m r)
  have cn (r : ℝ) (hr : 0<r) : 0≤c r := by
    have eq : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
    have ep : 0≤E m r := sqrt_nonneg _
    have pos : 0≤E m r-m := by nlinarith [sq_nonneg r]
    dsimp [c]
    positivity
  have dc (r : ℝ) : density e m r=c r*((E m r+r-m)^2)⁻¹ := by
    unfold density c
    rw [div_eq_mul_inv _ (E m r * _),mul_inv_rev]
    ring
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun r => ‖density e m r*p r‖)
    (fun n => ((height_measurable diamond ε (h n) e m).mul hp).aestronglyMeasurable) hi.norm
  · intro n
    filter_upwards [hpos] with r hr
    have he := ((projected_pole_limit diamond ε hm hr h hl).1 n).2
    have nn : 0 ≤ heightDensity diamond ε (h n) e m r := mul_nonneg (cn r hr)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [norm_mul,norm_mul,Real.norm_of_nonneg nn,Real.norm_of_nonneg (infrared_bound e hm hr).1,dc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (cn r hr)) (norm_nonneg _)
  · filter_upwards [hpos] with r hr
    rw [dc]
    exact (((projected_pole_limit diamond ε hm hr h hl).2.const_mul (c r)).mul_const (p r))

/-- In particular no separate radial cutoff is required in this limiting
integral for the uniquely repaired endpoint from the manuscript. -/
theorem repaired_cut_boundary {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) {m L e : ℝ} (hm : 0<m) (hL : 0<L) (he : e≠0)
    (u : UnitVector (WilsonBallSpace (Fin 248))) (h : ℕ → Height)
    (hl : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r in Set.Ioi 0, heightDensity diamond ε (h n) e m r*(endpointMark m L u r)^2)
      atTop (𝓝 (∫ r in Set.Ioi 0, density e m r*(endpointMark m L u r)^2)) := by
  apply smeared_cut_boundary diamond ε hm e h hl
  · apply Measurable.pow_const
    unfold endpointMark E
    apply Complex.continuous_re.measurable.comp
    apply normal_shell_characteristic_continuous.measurable.comp
    fun_prop
  · simpa using (repaired_cut_iff hm hL he u 1).mpr rfl

/-- A fixed vectorial pole height also leaves the hard real-photon coefficient
unchanged. The correction factor tends to one as the charged virtuality grows. -/
theorem fixed_height_cut_tail {V : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) (h : Height) (e : ℝ) {m : ℝ} (hm : 0<m) :
    Tendsto (fun r => r*heightDensity diamond ε h e m r) atTop (𝓝 (e^2/(16*π^2))) := by
  let D (r : ℝ) := (E m r+r)^2-m^2
  have top : Tendsto D atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun r : ℝ => r^2) _ (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have H : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
    dsimp [D]
    nlinarith [sq_nonneg r,mul_nonneg (show 0≤E m r from sqrt_nonneg _) hr]
  have small : Tendsto (fun r => (h:ℝ)/D r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp top).const_mul (h:ℝ)
  have lim : Tendsto (fun r => (1+((h:ℝ)/D r)^2)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (small.pow 2)).inv₀ (by norm_num)
  apply (show Tendsto (fun r => (r*density e m r)*(1+((h:ℝ)/D r)^2)⁻¹) atTop
      (𝓝 (e^2/(16*π^2))) by simpa using (scaled_density_limit e hm).mul lim).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let w := E m r+r
  have ep : 0≤E m r := sqrt_nonneg _
  have eq : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
  have hw : m<w := by dsimp [w]; nlinarith [sq_nonneg r]
  have hm1 := sub_pos.mpr hw
  have hm2 := add_pos (hm.trans hw) hm
  have fact : D r=(w-m)*(w+m) := by dsimp [D,w]; ring
  have den : 0<D r := fact ▸ mul_pos hm1 hm2
  have hh : 0<(D r)^2+(h:ℝ)^2 := by positivity
  have rel : (1+((h:ℝ)/D r)^2)⁻¹=(D r)^2/((D r)^2+(h:ℝ)^2) := by
    rw [div_pow,show (1:ℝ) + (h:ℝ)^2/(D r)^2 = ((D r)^2+(h:ℝ)^2)/(D r)^2 by field_simp,inv_div]
  dsimp only [heightDensity]
  rw [(character_pole_squares diamond ε h _).1]
  change r*density e m r*(1+((h:ℝ)/D r)^2)⁻¹ =
    r*(e^2/(4*π^2)*(r*(E m r-m)/E m r)*((w+m)^2*((D r)^2+(h:ℝ)^2)⁻¹))
  rw [rel]
  change r*(e^2/(4*π^2)*(r*(E m r-m)/(E m r*(w-m)^2))) * _ = _
  rw [fact,mul_pow]
  field_simp [hm1.ne',hm2.ne',show E m r≠0 by exact (sqrt_pos.mpr (by positivity)).ne']

end UV.OpenRadiativeCut
