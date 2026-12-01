import UV.NeutralTipLattice

/-! Radial scaling of the true transverse chord on an arbitrary full-rank
spatial reciprocal lattice. The comparison constants may depend on the
lattice, with no restriction on the direction of a lifted chord. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open UV.SectorPlane UV.NeutralTipCharge Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open private UV.NeutralTipMaxwell.dual_chord_bounds from UV.NeutralTipLattice
open private UV.NeutralTipCharge.sqrt_log_tip from UV.NeutralTipChargeTail

private theorem cubic_scalar_scaled {d : ℝ} (hd : 0<d) :
    ∃ B, 0≤B ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ y : Spatial,
      sqrt r*(scalarVariance (fun _ => d) ((2*π/d)^3) r (sqrt r • y)/2) ≤ B*(1+‖y‖^3) := by
  let L := 2*π/d
  let V := L^3
  have hL : 0<L := by dsimp [L]; positivity
  have hv : 0<V := pow_pos hL 3
  obtain ⟨K,k0,image⟩ := cubic_local_kernel hd
  let c := L/2
  have hc : 0<c := half_pos hL
  let M := (26/d)*(exp (2*d)/(2*d)^2)/(4*V)
  have hm : 0≤M := by dsimp [M]; positivity
  refine ⟨3*(K+(16*π)⁻¹+M/c),by positivity,?_⟩
  intro r hr y
  let z := sqrt r • y
  let t := ‖y‖
  let a := sqrt r
  have ha : 0<a := sqrt_pos.mpr hr.1
  have ha1 : a≤1 := sqrt_le_one.mpr hr.2
  have ha2 : a^2=r := sq_sqrt hr.1.le
  have ar : a*r≤1 := mul_le_one₀ ha1 hr.1.le hr.2
  have zn : ‖z‖=a*t := by simp only [z,a,t,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  have major : t+t^2+t^3≤3*(1+t^3) := by
    have nt : 0≤t := norm_nonneg _
    by_cases ht : t≤1
    · linarith [pow_le_one₀ nt ht (n:=2),pow_nonneg nt 3]
    · have h := le_of_not_ge ht
      have h1 : t≤t^3 := by simpa using pow_le_pow_right₀ h (by decide : 1≤(3:ℕ))
      have h2 := pow_le_pow_right₀ h (by decide : 2≤(3:ℕ))
      linarith
  let S := scalarVariance (fun _ => d) V r z/2
  change a*S≤_
  have point : a*S≤(K+(16*π)⁻¹+M/c)*(t+t^2+t^3) := by
    by_cases hz : ‖z‖≤c
    · have err := (abs_le.mp (short_scalar_remainder hd (fun _ => le_rfl) V hr.1 k0 (image r hr.1) z hz)).2
      have up := flat_chord_upper hr.1 (norm_nonneg z)
      have eqn : a*(‖z‖^2*K+‖z‖/(16*π*r)) = K*(a*r*t^2)+(16*π)⁻¹*t := by
        rw [zn,mul_pow,ha2]
        have e : a*(a*t/(16*π*r))=(16*π)⁻¹*t := by
          field_simp [hr.1.ne',pi_ne_zero]
          nlinarith only [congrArg (fun x : ℝ => x*t) ha2]
        rw [mul_add,e]; ring
      calc
        a*S ≤ a*(‖z‖^2*K+‖z‖/(16*π*r)) := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [err,up]) ha.le
        _ = _ := eqn
        _ ≤ K*t^2+(16*π)⁻¹*t := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg t) ar) k0
        _ ≤ _ := by
          have tn : 0≤t := norm_nonneg _
          nlinarith only [mul_nonneg k0 tn,mul_nonneg k0 (pow_nonneg tn 3),
            mul_nonneg (inv_nonneg.mpr (by positivity : 0≤16*π)) (add_nonneg (sq_nonneg t) (pow_nonneg tn 3)),
            mul_nonneg (div_nonneg hm hc.le) (show 0≤t+t^2+t^3 by positivity)]
    · have sum := weight_sum hd (fun _ => le_rfl) hr.1
      have sums := (torus_projection_identity hd (fun _ => le_rfl) hr.1 hv z).1
      have upper : S≤M*‖z‖^2/(r^2) := by
        have leS : (∑' k,scalarTerm (fun _ => d) r z k) ≤ ‖z‖^2*((26/d)*(exp (2*d)/(2*r*d)^2)) := by
          have b := sums.tsum_le_tsum (fun k => (transverse_le_scalar (fun _ => d) r z k).2.2)
            (sum.1.mul_left (‖z‖^2))
          rw [tsum_mul_left] at b
          have e : exp (2*r*d)≤exp (2*d) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hr.2 hd.le])
          exact b.trans (mul_le_mul_of_nonneg_left (sum.2.trans (by gcongr)) (sq_nonneg _))
        have sc : S=(∑' k,scalarTerm (fun _ => d) r z k)/(4*V) := by dsimp [S,scalarVariance]; ring
        rw [sc]
        apply (div_le_div_of_nonneg_right leS (by positivity : 0≤4*V)).trans_eq
        dsimp only [M]
        field_simp
      have bound : a⁻¹≤t/c := by
        rw [←one_div,div_le_div_iff₀ ha hc]
        rw [zn] at hz
        linarith
      calc
        a*S ≤ a*(M*‖z‖^2/r^2) := mul_le_mul_of_nonneg_left upper ha.le
        _ = M*a⁻¹*t^2 := by rw [zn,←ha2]; field_simp
        _ ≤ (M/c)*t^3 := by
          have est := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound hm) (sq_nonneg t)
          convert est using 1
          ring
        _ ≤ _ := by
          have tn : 0≤t := norm_nonneg _
          nlinarith only [mul_nonneg (div_nonneg hm hc.le) (add_nonneg tn (sq_nonneg t)),
            mul_nonneg (add_nonneg k0 (inv_nonneg.mpr (by positivity : 0≤16*π))) (show 0≤t+t^2+t^3 by positivity)]
  exact point.trans ((mul_le_mul_of_nonneg_left major (by positivity)).trans_eq (by ring))

/-- Uniform upper bound and a strictly positive small-depth lower bound
for every nonzero lifted heat direction, after multiplying by sqrt(r). -/
theorem lattice_chord_scaling (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) :
    (∃ B, 0≤B ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ y : Spatial,
      sqrt r*latticeHeatChord A V r y ≤ B*(1+‖y‖^3)) ∧
    (∃ b, 0<b ∧ ∀ y : Spatial, y≠0 → ∀ᶠ r in 𝓝[>] (0:ℝ),
      b*‖y‖≤sqrt r*latticeHeatChord A V r y) := by
  obtain ⟨d,D,U,L,Q,hd,hD,hU,hL,hQ,cmp⟩ := lattice_variance_comparison A hV
  obtain ⟨_,M,_,hM,up⟩ := UV.NeutralTipMaxwell.dual_chord_bounds A hd
  obtain ⟨m,_,hm,_,lo⟩ := UV.NeutralTipMaxwell.dual_chord_bounds A hD
  have scale (d a : ℝ) (y : Spatial) : comparisonChord A d (a • y)=a • comparisonChord A d y := by
    rw [comparisonChord,map_smul,smul_comm]; rfl
  constructor
  · obtain ⟨B,hB,bound⟩ := cubic_scalar_scaled hd
    let M' := max 1 (M^3)
    refine ⟨U*B*M',mul_nonneg (mul_nonneg hU.le hB) (zero_le_one.trans (le_max_left ..)),?_⟩
    intro r hr y
    have e := (cmp hr.1 (sqrt r • y)).2.2.1
    rw [scale] at e
    simp only [latticeHeatChord,if_pos hr]
    calc
      _ ≤ U*(sqrt r*(scalarVariance (fun _ => d) ((2*π/d)^3) r (sqrt r • comparisonChord A d y)/2)) := by
        have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ)≤2)) (sqrt_nonneg r)
        convert h using 1; ring
      _ ≤ U*(B*(1+‖comparisonChord A d y‖^3)) := mul_le_mul_of_nonneg_left (bound r hr _) hU.le
      _ ≤ U*B*M'*(1+‖y‖^3) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (up y).2 3
        rw [mul_pow] at h
        have dom : 1+‖comparisonChord A d y‖^3≤M'*(1+‖y‖^3) := by
          rw [mul_add,mul_one]
          exact add_le_add (le_max_left ..) (h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (norm_nonneg _) _)))
        rw [←mul_assoc]
        exact (mul_le_mul_of_nonneg_left dom (mul_nonneg hU.le hB)).trans_eq (by ring)
  · refine ⟨L*m/(32*π),by positivity,?_⟩
    intro y hy
    let w := comparisonChord A D y
    have wn : 0<‖w‖ := (mul_pos hm (norm_pos_iff.mpr hy)).trans_le (lo y).1
    obtain ⟨_,_,_,_,_,err⟩ := heat_chord_bounds hD
    obtain ⟨K,near⟩ := err w
    have lim := chord_tip_with_log_error (norm_nonneg w) (fun r => heatChord D ((2*π/D)^3) r w) K near
    have g (r : ℝ) := @log_gap_bound d r hd
    have hs : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [sqrt_zero] using ((continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    have hl : Tendsto (fun r : ℝ => sqrt r*|log r|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_zero] using UV.NeutralTipCharge.sqrt_log_tip.abs
    let E := Q*(2*d+|log (2*d)|+1)/2
    have E0 : 0≤E := by dsimp [E]; positivity
    have elog : Tendsto (fun r : ℝ => E*(sqrt r*(1+|log r|))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,zero_add,mul_add,mul_one] using (hs.add hl).const_mul E
    have delta := (lim.const_mul L).sub elog
    simp only [sub_zero] at delta
    have lo' : L*(m*‖y‖)/(32*π)<L*(‖w‖/(16*π)) := by
      have one : m*‖y‖ ≤ ‖w‖ := (lo y).1
      calc
        _ < (L*(2*‖w‖))/(32*π) := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [one,wn]) hL) (by positivity)
        _ = _ := by ring
    filter_upwards [delta.eventually_const_lt lo', self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with r h hr h1
    have rr : r∈Ioc (0:ℝ) 1 := ⟨hr,h1.le⟩
    have c := (cmp rr.1 (sqrt r • y)).2.2.2
    rw [scale] at c
    have conn := (torus_projection_identity hD (fun _ => le_rfl) rr.1 (by positivity : 0<(2*π/D)^3) (sqrt r • w)).2.2.2
    have nonneg : 0≤(∑' k, endpointTerm (fun _ => D) r (sqrt r • w) k)/(2*π/D)^3 := by
      exact div_nonneg (tsum_nonneg (endpoint_nonneg (fun _ => D) r (sqrt r • w))) (by positivity)
    rw [heatChord,if_pos rr] at h
    rw [latticeHeatChord,if_pos rr]
    have G := mul_le_mul_of_nonneg_left (g r rr.1 rr.2) hQ
    have comb : L*variance (fun _ => D) ((2*π/D)^3) r (sqrt r • w) ≤
        latticeVariance A V r (sqrt r • y)+2*E*(1+|log r|) := by
      change _ ≤ _
      rw [conn] at c
      dsimp only [E]
      nlinarith only [c,G,mul_nonneg hL.le nonneg]
    calc
      L*m/(32*π)*‖y‖ = L*(m*‖y‖)/(32*π) := by ring
      _ ≤ L*(sqrt r*(variance (fun _ => D) ((2*π/D)^3) r (sqrt r • w)/2)) -
          E*(sqrt r*(1+|log r|)) := h.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left comb (sqrt_nonneg r)]

end UV.NeutralTipMaxwell
