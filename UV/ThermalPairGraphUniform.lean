import UV.ThermalPairGraph
import Mathlib.Analysis.SumIntegralComparisons

/-! Uniform normalized lattice bounds for the absolute bare graph
estimates. The frequency bound uses antitone integral comparison, so it
remains bounded as the Matsubara spacing goes to zero. -/

noncomputable section
namespace UV.ThermalPair.Graph
open Real Set MeasureTheory UV.SectorPlane

private def lorentzian (k s : ℝ) : ℝ := (1+(s/k)^2)⁻¹

private theorem lorentzian_nonneg (k s : ℝ) : 0≤lorentzian k s := by
  unfold lorentzian
  positivity

private theorem lorentzian_sum {t k : ℝ} (ht : 0<t) (hk : 0<k) :
    Summable (fun n : ℤ => lorentzian k (t*(n:ℝ))) ∧
      t*(∑' n : ℤ, lorentzian k (t*(n:ℝ))) ≤ t+π*k := by
  let c := t/k
  have hc : 0<c := div_pos ht hk
  let F := fun x : ℝ => (1+(c*x)^2)⁻¹
  have form (x : ℝ) : lorentzian k (t*x)=F x := by
    unfold lorentzian F c
    congr 3
    ring
  have pos (x : ℝ) : 0≤F x := by dsimp [F]; positivity
  have anti : AntitoneOn F (Ici 0) := by
    intro x hx y _ hxy
    apply inv_anti₀ (by positivity)
    exact add_le_add_left (pow_le_pow_left₀ (mul_nonneg hc.le hx)
      (mul_le_mul_of_nonneg_left hxy hc.le) 2) _
  have part (N : ℕ) : (∑ n ∈ Finset.range N,F ((n+1:ℕ):ℝ)) ≤ c⁻¹*(π/2) := by
    have ant : AntitoneOn F (Icc 0 (0+(N:ℝ))) :=
      anti.mono (fun _ h => h.1)
    calc
      _ ≤ ∫ x in (0:ℝ)..(N:ℝ), F x := by simpa only [zero_add] using ant.sum_le_integral
      _ = c⁻¹*(arctan (c*N)) := by
        rw [show F = fun x : ℝ => (1+(c*x)^2)⁻¹ from rfl,
          intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹) hc.ne',
          mul_zero,integral_inv_one_add_sq,arctan_zero,sub_zero,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (inv_nonneg.mpr hc.le)
  have sumTail : Summable (fun n : ℕ => F ((n+1:ℕ):ℝ)) :=
    summable_of_sum_range_le (fun n => pos _) part
  have tailBound : (∑' n : ℕ, F ((n+1:ℕ):ℝ)) ≤ c⁻¹*(π/2) :=
    le_of_tendsto' sumTail.hasSum.tendsto_sum_nat part
  have sumNat : Summable (fun n : ℕ => F n) := (summable_nat_add_iff 1).1 sumTail
  have sumInt : Summable (fun n : ℤ => F n) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    exact ⟨sumNat,by simpa [F] using sumNat⟩
  simp_rw [form]
  refine ⟨sumInt,?_⟩
  have evenF (n : ℤ) : F (-n)=F n := by simp [F]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun n : ℤ => F n)
    (by simpa only [Int.cast_neg] using evenF) sumInt]
  have eq : (∑' n : ℕ+, F (n:ℤ)) = ∑' n : ℕ, F ((n+1:ℕ):ℝ) := by
    simpa only [Int.cast_natCast] using
      (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => F n))
  rw [eq,show F (0:ℤ)=1 by simp [F],nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left tailBound
    (by norm_num : (0:ℝ)≤2)) 1) ht.le).trans_eq
  dsimp [c]
  field_simp

/-- The normalized sum of two massive propagator bounds stays bounded
as the half-integer frequency spacing decreases. -/
theorem charged_frequency_uniform {m t t₀ : ℝ} (hm : 0<m) (ht : 0<t) (ht₀ : t≤t₀) :
    t*(∑' n, (freqBound m t n)^2) ≤ m⁻¹^2*(t₀+2*π*m) := by
  have L := lorentzian_sum (half_pos ht) hm
  have b (n : ℤ) : (freqBound m t n)^2 ≤ m⁻¹^2*lorentzian m ((t/2)*(n:ℝ)) := by
    have h (n : ℤ) : ((n:ℝ)+1/2)^2 ≥ ((n:ℝ)/2)^2 := by
      by_cases hn : 0≤n
      · have h0 : (0:ℝ)≤(n:ℝ) := by exact_mod_cast hn
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · have h₁ : (n:ℝ)≤ -1 := by exact_mod_cast (show n≤ -1 by omega)
        have heq : ((n:ℝ)+1/2)^2 = (-(n:ℝ)-1/2)^2 := by ring
        rw [heq,show ((n:ℝ)/2)^2 = (-(n:ℝ)/2)^2 by ring]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [freqBound,twoBand_frequency_bound_sq]
    change ((t*((n:ℝ)+1/2))^2+m^2)⁻¹ ≤ m⁻¹^2*lorentzian m ((t/2)*(n:ℝ))
    have eq : m⁻¹^2*lorentzian m ((t/2)*(n:ℝ)) = (((t/2)*(n:ℝ))^2+m^2)⁻¹ := by
      unfold lorentzian
      field_simp
      ring
    rw [eq]
    apply inv_anti₀ (by positivity)
    calc _ = t^2*((n:ℝ)/2)^2+m^2 := by ring
         _ ≤ t^2*((n:ℝ)+1/2)^2+m^2 := add_le_add_right (mul_le_mul_of_nonneg_left (h n) (sq_nonneg t)) _
         _ = _ := by ring
  have s := (frequency_square_summable (m := m) ht).tsum_le_tsum b (L.1.mul_left (m⁻¹^2))
  rw [tsum_mul_left] at s
  apply (mul_le_mul_of_nonneg_left s ht.le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg m⁻¹)
  linarith only [L.2,ht₀]

private theorem radius_axis {d : ℝ} (hd : 0<d) (p : OrderedHopWinding) (j : Fin 3) :
    d*|(p j:ℝ)|≤radius d p := by
  have h := PiLp.norm_apply_le (orderedTorusMomentum (fun _ => d) p) j
  change |d*(p j:ℝ)|≤_ at h
  simpa only [abs_mul,abs_of_pos hd] using h

private theorem exp_lorentzian {s : ℝ} (hs : 0≤s) : exp (-s)≤3*lorentzian 1 s := by
  have one := one_le_exp_iff.mpr hs
  have sq := pow_div_factorial_le_exp s hs 2
  norm_num at sq
  have bound : 1+s^2≤3*exp s := by linarith
  rw [exp_neg,lorentzian,div_one,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact bound

/-- A uniform normalized reciprocal-lattice bound for a spatial
exponential. Its proof keeps the three spatial coordinates. -/
theorem spatial_exp_uniform {d d₀ r : ℝ} (hd : 0<d) (h₀ : d≤d₀) (hr : 0<r) :
    Summable (fun p => exp (-r*radius d p)) ∧
      d^3*(∑' p, exp (-r*radius d p)) ≤ (3*(d₀+3*π/r))^3 := by
  let q := r*d/3
  have hq : 0<q := by dsimp [q]; positivity
  let f (n : ℤ) := 3*lorentzian 1 (q*n)
  have sumf := (lorentzian_sum hq zero_lt_one).1.mul_left 3
  have pf (n : ℤ) : 0≤f n := mul_nonneg (by norm_num) (lorentzian_nonneg _ _)
  have bound (p : OrderedHopWinding) : exp (-r*radius d p)≤∏ j, f (p j) := by
    calc
      _ ≤ ∏ j : Fin 3, exp (-q*|(p j:ℝ)|) := by
        rw [← exp_sum,exp_le_exp,Fin.sum_univ_three]
        dsimp only [q]
        nlinarith only [mul_le_mul_of_nonneg_left (radius_axis hd p 0) hr.le,
          mul_le_mul_of_nonneg_left (radius_axis hd p 1) hr.le,
          mul_le_mul_of_nonneg_left (radius_axis hd p 2) hr.le]
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
        intro j _
        have h := exp_lorentzian (mul_nonneg hq.le (abs_nonneg (p j:ℝ)))
        rw [←neg_mul] at h
        have eq : lorentzian 1 (q*|(p j:ℝ)|)=lorentzian 1 (q*(p j:ℝ)) := by
          simp [lorentzian,mul_pow,sq_abs]
        rw [eq] at h
        exact h
  have major := wilson_summable_product (fun (_ : Fin 3) => pf) (fun _ => sumf)
  have s := major.of_nonneg_of_le (fun _ => (exp_pos _).le) bound
  refine ⟨s,?_⟩
  have all := s.tsum_le_tsum bound major
  rw [sum_independent (fun (_ : Fin 3) => f) (fun _ => pf) (fun _ => sumf)] at all
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at all
  have df : d*(∑' n,f n) ≤ 3*(d₀+3*π/r) := by
    have h := (lorentzian_sum hq zero_lt_one).2
    have e (x : ℝ) : q*x=(r/3)*(d*x) := by dsimp [q]; ring
    rw [e,mul_one] at h
    have h' : d*(∑' n : ℤ,lorentzian 1 (q*n)) ≤ (q+π)/(r/3) :=
      (le_div_iff₀ (show 0<r/3 by positivity)).2 (by rw [mul_comm]; exact h)
    change d*(∑' n : ℤ,3*lorentzian 1 (q*n))≤_
    rw [tsum_mul_left,←mul_assoc,mul_comm d (3:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply h'.trans
    have eq : (q+π)/(r/3) = d+3*π/r := by dsimp [q]; field_simp
    rw [eq]
    exact add_le_add_right h₀ _
  calc _ ≤ d^3*(∑' n,f n)^3 := mul_le_mul_of_nonneg_left all (by positivity)
       _ = (d*(∑' n,f n))^3 := (mul_pow ..).symm
       _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hd.le (tsum_nonneg pf)) df 3

/-- The magnetic numerator pays for a uniformly bounded soft frequency
sum before the remaining spatial exponential is summed. -/
theorem magnetic_uniform {t t₀ d d₀ r : ℝ} (ht : 0<t) (ht₀ : t≤t₀)
    (hd : 0<d) (hd₀ : d≤d₀) (hr : 0<r) :
    (t*d^3)*(∑' p, magneticLine t d r p) ≤ (t₀+π/r)*(3*(d₀+3*π/r))^3 := by
  have ht₀p := ht.trans_le ht₀
  have fiber (p : OrderedHopWinding) :
      t*(∑' n, magneticLine t d r (n,p)) ≤ (t₀+π/r)*exp (-r*radius d p) := by
    let k := radius d p
    have hk : 0≤k := norm_nonneg _
    by_cases hzero : k=0
    · simp [magneticLine,show radius d p=0 from hzero]
      positivity
    have kpos := lt_of_le_of_ne hk (Ne.symm hzero)
    have eq (n : ℤ) : magneticLine t d r (n,p)=exp (-(2*r)*k)*lorentzian k (t*n) := by
      change k^2*exp (-(2*r)*k)/((t*(n:ℝ))^2+k^2) = _
      have pos : 0<(t*(n:ℝ))^2+k^2 := by positivity
      unfold lorentzian
      field_simp [kpos.ne',pos.ne']
      ring
    simp_rw [eq,tsum_mul_left,←mul_assoc,mul_comm t (exp _),mul_assoc]
    apply (mul_le_mul_of_nonneg_left (lorentzian_sum ht kpos).2 (exp_pos _).le).trans
    rw [show -(2*r)*k=(-r*k)+(-r*k) by ring,exp_add,mul_assoc]
    have poly : k*exp (-r*k)≤r⁻¹ := by
      rw [show -r*k=-(r*k) by ring,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      calc k ≤ exp (r*k)/r := (le_div_iff₀ hr).2 (by linarith [add_one_le_exp (r*k)])
           _ = _ := by rw [div_eq_mul_inv,mul_comm]
    have decay : exp (-r*k)≤1 := exp_le_one_iff.mpr (by nlinarith)
    have hcap : exp (-r*k)*(t+π*k) ≤ t₀+π/r := by
      rw [mul_add,mul_left_comm _ π,div_eq_mul_inv]
      exact add_le_add ((mul_le_of_le_one_left ht.le decay).trans ht₀)
        (mul_le_mul_of_nonneg_left (by rwa [mul_comm]) pi_pos.le)
    exact (mul_le_mul_of_nonneg_left hcap (exp_pos _).le).trans_eq (mul_comm ..)
  obtain ⟨sp,spBound⟩ := spatial_exp_uniform hd hd₀ hr
  have all := (magnetic_summable ht hd hr).prod_symm
  have nested := all.prod.mul_left t
  have le := nested.tsum_le_tsum fiber (sp.mul_left (t₀+π/r))
  have ex : (∑' p : OrderedHopWinding, ∑' n : ℤ, magneticLine t d r (n,p)) =
      ∑' q, magneticLine t d r q :=
    all.tsum_prod.symm.trans ((Equiv.prodComm OrderedHopWinding ℤ).tsum_eq _)
  rw [tsum_mul_left,tsum_mul_left,ex] at le
  calc
    _ = d^3*(t*(∑' p, magneticLine t d r p)) := by ring
    _ ≤ d^3*((t₀+π/r)*(∑' p, exp (-r*radius d p))) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = (t₀+π/r)*(d^3*(∑' p, exp (-r*radius d p))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left spBound (by positivity : 0≤t₀+π/r)

/-- The retained charged heat factor carries a uniform normalized volume
bound at each positive width. -/
theorem heat_uniform {d d₀ u : ℝ} (hd : 0<d) (hd₀ : d≤d₀) (hu : 0<u) :
    d^3*(∑' p,heat d u p) ≤ exp (1/(4*u))*(3*(d₀+3*π))^3 := by
  obtain ⟨sp,hsp⟩ := spatial_exp_uniform hd hd₀ (show (0:ℝ)<1 by norm_num)
  have point (p : OrderedHopWinding) : heat d u p≤exp (1/(4*u))*exp (-1*radius d p) := by
    let k := radius d p
    rw [←exp_add,heat,exp_le_exp]
    change -u*k^2≤1/(4*u)+ -1*k
    have sq := sq_nonneg (2*u*k-1)
    have q : -u*k^2+k≤1/(4*u) := by
      apply (le_div_iff₀ (show 0<4*u by positivity)).2
      nlinarith only [sq]
    linarith only [q]
  have h := (heat_summable hd hu).tsum_le_tsum point (sp.mul_left (exp (1/(4*u))))
  rw [tsum_mul_left] at h
  calc
    _ ≤ d^3*(exp (1/(4*u))*(∑' p, exp (-1*radius d p))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = exp (1/(4*u))*(d^3*(∑' p, exp (-1*radius d p))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [div_one] using hsp) (exp_pos _).le

/-- Every routed bare contraction has a normalized bound uniform in
decreasing time and space spacings. The prefactor assigns one measure
normalization to each independent charged circulation and photon chord. -/
theorem absolute_uniform {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : MomentumNetwork V E) (T : Finset E) (b : V→Transfer) {N : V→ℕ}
    (L : (MomentumNetwork.Chords T→Transfer)→(v : V)→Cycle (N v))
    {t t₀ d d₀ r u m : ℝ} (ht : 0<t) (ht₀ : t≤t₀) (hd : 0<d) (hd₀ : d≤d₀)
    (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let n := Fintype.card (MomentumNetwork.Chords T)
    let photon := (t₀+π/r)*(3*(d₀+3*π/r))^3
    let charged := exp (1/(4*u))*(3*(d₀+3*π))^3*(m⁻¹^2*(t₀+2*π*m))
    (t*d^3)^(n+Fintype.card V)*(∑' q,‖amplitude G T b L t d r u m q‖) ≤
      photon^n*∏ v,m⁻¹^(N v)*charged := by
  classical
  intro n photon charged
  let x := t*d^3
  have hx : 0≤x := by dsimp [x]; positivity
  have hp := magnetic_uniform ht ht₀ hd hd₀ hr
  have psum : 0≤∑' q,magneticLine t d r q := tsum_nonneg (magnetic_nonneg t d r)
  have pbound : (x*(∑' q,magneticLine t d r q))^n≤photon^n :=
    pow_le_pow_left₀ (mul_nonneg hx psum) hp n
  have cpos (v : V) : 0≤x*cycleCost (N v) t d u m := by
    unfold cycleCost
    exact mul_nonneg hx (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _)
      (tsum_nonneg (fun _ => (exp_pos _).le))) (tsum_nonneg (fun _ => sq_nonneg _)))
  have cbound (v : V) : x*cycleCost (N v) t d u m≤m⁻¹^(N v)*charged := by
    unfold x cycleCost
    rw [show (t*d^3)*(m⁻¹^(N v)*(∑' p,heat d u p)*(∑' n,(freqBound m t n)^2)) =
      m⁻¹^(N v)*((d^3*(∑' p,heat d u p))*(t*(∑' n,(freqBound m t n)^2))) by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hm.le) _)
    exact mul_le_mul (heat_uniform hd hd₀ hu) (charged_frequency_uniform hm ht ht₀)
      (mul_nonneg ht.le (tsum_nonneg (fun _ => sq_nonneg _))) (by
        have := hd.trans_le hd₀
        positivity)
  have h := mul_le_mul_of_nonneg_left (absolute G T b L ht hd hr hu hm).2 (pow_nonneg hx (n+Fintype.card V))
  apply h.trans
  rw [show x^(n+Fintype.card V) * ((∑' q,magneticLine t d r q)^n * ∏ v,cycleCost (N v) t d u m) =
    (x*(∑' q,magneticLine t d r q))^n * ∏ v,x*cycleCost (N v) t d u m by
      rw [pow_add,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
      ring]
  apply mul_le_mul pbound (Finset.prod_le_prod (fun j _ => cpos j) (fun j _ => cbound j))
    (Finset.prod_nonneg (fun j _ => cpos j))
  exact (pow_nonneg (mul_nonneg hx psum) n).trans pbound

/-- On growing cubic tori and at inverse temperatures bounded below,
the normalized bound uses the physical factor (1/(βL³)) per loop. -/
theorem absolute_uniform_torus {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : MomentumNetwork V E) (T : Finset E) (N : V→ℕ)
    {L₀ β₀ r u m : ℝ} (hL₀ : 0<L₀) (hβ₀ : 0<β₀) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    ∃ K : ℝ, 0≤K ∧ ∀ {L β : ℝ}, L₀≤L → β₀≤β →
      ∀ (b : V→Transfer) (A : (MomentumNetwork.Chords T→Transfer)→(v : V)→Cycle (N v)),
        let n := Fintype.card (MomentumNetwork.Chords T)+Fintype.card V
        ((β*L^3)⁻¹)^n*(∑' q, ‖amplitude G T b A (2*π/β) (2*π/L) r u m q‖)≤K := by
  let c := 2*π
  let t₀ := c/β₀
  let d₀ := c/L₀
  let n := Fintype.card (MomentumNetwork.Chords T)
  let p := n+Fintype.card V
  let photon := (t₀+π/r)*(3*(d₀+3*π/r))^3
  let charged := exp (1/(4*u))*(3*(d₀+3*π))^3*(m⁻¹^2*(t₀+2*π*m))
  have hc : 0<c := by dsimp [c]; positivity
  have ht₀ : 0<t₀ := div_pos hc hβ₀
  have hd₀ : 0<d₀ := div_pos hc hL₀
  refine ⟨(photon^n*∏ v,m⁻¹^(N v)*charged)/(c^4)^p,?_ ,?_⟩
  · apply div_nonneg
    · have hp : 0≤photon := by dsimp [photon]; positivity
      have hch : 0≤charged := by dsimp [charged]; positivity
      exact mul_nonneg (pow_nonneg hp _) (Finset.prod_nonneg fun _ _ =>
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _) hch)
    · positivity
  · intro L β hL hβ b A q
    have hβp := hβ₀.trans_le hβ
    have hLp := hL₀.trans_le hL
    have e : (c/β)*(c/L)^3=c^4*(β*L^3)⁻¹ := by field_simp [hβp.ne',hLp.ne']
    have h := absolute_uniform G T b A (div_pos hc hβp)
      (div_le_div_of_nonneg_left hc.le hβ₀ hβ) (div_pos hc hLp)
      (div_le_div_of_nonneg_left hc.le hL₀ hL) hr hu hm
    change ((c/β)*(c/L)^3)^p*(∑' x, ‖amplitude G T b A (c/β) (c/L) r u m x‖)≤
      photon^n*∏ v,m⁻¹^(N v)*charged at h
    rw [e,mul_pow,mul_assoc] at h
    apply (le_div_iff₀ (by positivity : 0<(c^4)^p)).2
    rw [mul_comm]
    exact h

end UV.ThermalPair.Graph
