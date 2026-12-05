import UV.PowerRadialGround
import UV.CompletionWeightedRadialSource

/-! Comparison at a singular radial endpoint in the original metric. The
barrier has the exact angular exponent; its bounded correction tends to one. -/
noncomputable section
open Filter MeasureTheory Real Set UV.WeightedRadial
open scoped Topology
namespace UV.FreeSlopeTip
private theorem flux_interval {a b : ℝ} (hab : a<b) (p u v : ℝ→ℝ)
    (hp : ∀ r∈Ioo a b, 0<p r) (hu : ContinuousOn u (Icc a b)) (ha : 0≤u a) (hb : 0≤u b)
    (du : ∀ r∈Ioo a b, HasDerivAt u (p r*v r) r)
    (dv : ∀ r∈Ioo a b, u r<0 → ∃ z : ℝ, z<0 ∧ HasDerivAt v z r) :
    ∀ r∈Icc a b, 0≤u r := by
  let t := fun s : ℝ => a+(b-a)*s
  have dt (s) : HasDerivAt t (b-a) s := by
    simpa [t] using (((hasDerivAt_id s).const_mul (b-a)).const_add a)
  have win {s : ℝ} (h : s∈Ioo (0:ℝ) 1) : t s∈Ioo a b := by
    dsimp [t]; constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) h.1,
      mul_pos (sub_pos.mpr hab) (sub_pos.mpr h.2)]
  have closed {s : ℝ} (h : s∈Icc (0:ℝ) 1) : t s∈Icc a b := by
    dsimp [t]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h.1,
      mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h.2)]
  have H := weighted_flux_barrier (fun s => p (t s)*(b-a)) (u ∘ t) (v ∘ t)
    (fun s hs => mul_pos (hp _ (win hs)) (sub_pos.mpr hab))
    (hu.comp (fun s _ => (dt s).continuousAt.continuousWithinAt) (fun _ hs => closed hs))
    (by simpa [t] using ha) (by simpa [t] using hb)
    (fun s hs => by convert (du _ (win hs)).comp s (dt s) using 1; simp only [Function.comp_apply]; ring)
    (fun s hs hn => by
      obtain ⟨z,hz,dz⟩ := dv _ (win hs) hn
      exact ⟨z*(b-a),mul_neg_of_neg_of_pos hz (sub_pos.mpr hab),dz.comp s (dt s)⟩)
  intro r hr
  have hs : (r-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hr.2])⟩
  have eq : t ((r-a)/(b-a))=r := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  simpa only [Function.comp_apply,eq] using H _ hs

/-- Compare fluxes on a positive interval whose singular endpoint is only
attained as a limit. A negative interior difference forces decreasing flux. -/
private theorem tip_comparison {R : ℝ} {p u v : ℝ→ℝ}
    (hp : ∀ r∈Ioo 0 R, 0<p r) (hc : ContinuousOn u (Ioc 0 R))
    (hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0)) (edge : 0≤u R)
    (du : ∀ r∈Ioo 0 R, HasDerivAt u (p r*v r) r)
    (dv : ∀ r∈Ioo 0 R, u r<0 → ∃ z : ℝ, z<0 ∧ HasDerivAt v z r) :
    ∀ r∈Ioc 0 R, 0≤u r := by
  intro r hr
  rcases hr.2.eq_or_lt with eq|hs
  · simpa only [eq] using edge
  apply le_of_forall_pos_le_add
  intro ε he
  have near := hu.eventually_const_lt (neg_lt_zero.mpr he)
  obtain ⟨l,⟨hl,hlr⟩,hlε⟩ := (show ∀ᶠ l in 𝓝[>] (0:ℝ),
    (0<l ∧ l<r) ∧ -ε<u l from
    ((show ∀ᶠ l in 𝓝[>] (0:ℝ),0<l from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1))).and near).exists
  have H := flux_interval (hlr.trans hs) p (fun x => u x+ε) v
    (fun x h => hp x ⟨hl.trans h.1,h.2⟩)
    ((hc.add continuousOn_const).mono (fun x hx => ⟨hl.trans_le hx.1,hx.2⟩))
    (by dsimp; linarith) (add_nonneg edge he.le)
    (fun x hx => (du x ⟨hl.trans hx.1,hx.2⟩).add_const ε)
    (fun x hx hn => dv x ⟨hl.trans hx.1,hx.2⟩ (by dsimp at hn; linarith))
  exact H r ⟨hlr.le,hr.2⟩

def tipBarrier (F : ℝ→ℝ) (q b r : ℝ) :=
  leftSolution F q r * exp (-b*(∫ t in (0:ℝ)..r, F t))

private theorem barrier_flux {F : ℝ→ℝ} (hf : Continuous F) (fp : ∀ r : ℝ,0<r→0<F r)
    {r q b d : ℝ} (hr : 0<r) (df : HasDerivAt F d r) :
    let v := tipBarrier F q b
    let flux := fun x => (q-b*(F x)^2)*v x
    HasDerivAt v ((F r)⁻¹*flux r) r ∧
    HasDerivAt flux ((q^2*(F r)⁻¹-(2*b*q+2*b*d-b^2*(F r)^2)*F r)*v r) r := by
  intro v flux
  have dint := hf.integral_hasStrictDerivAt (0:ℝ) r
  have dv := (leftSolution_hasDerivAt F hf fp q hr).mul (dint.hasDerivAt.const_mul (-b)).exp
  have dd : HasDerivAt v ((F r)⁻¹*flux r) r := by
    convert dv using 1
    dsimp only [flux,v,tipBarrier,leftFlux]
    field_simp [(fp r hr).ne']; ring
  refine ⟨dd,?_⟩
  convert ((((df.pow 2).const_mul b).const_sub q).mul dd) using 1
  simp only [flux,Pi.pow_apply]
  field_simp [(fp r hr).ne']; ring

/-- For a positive Dirichlet mode, monotone comparison with matched upper
and lower barriers controls its ratio at any two sufficiently small radii. -/
theorem conformal_ratio_comparison {F d ψ η : ℝ→ℝ} (hf : Continuous F)
    (fp : ∀ r : ℝ,0<r→0<F r) (fz : F 0=0) (dtip : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0))
    (df : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt F (d r) r)
    {q E : ℝ} (hq : 0<q) (hE : 0≤E) (tip : Tendsto (leftSolution F q) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hc : Continuous ψ) (hz : ψ 0=0) (hp : ∀ r∈Ioo (0:ℝ) 1,0<ψ r)
    (dψ : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt ψ ((F r)⁻¹*η r) r)
    (dη : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt η ((q^2*(F r)⁻¹-E*F r)*ψ r) r) :
    ∃ b R : ℝ, 0<b ∧ 0<R ∧ R<1 ∧ ∀ x∈Ioc (0:ℝ) R, ∀ r∈Ioc (0:ℝ) x,
      ψ x / leftSolution F q x ≤ ψ r / leftSolution F q r ∧
      ψ r / tipBarrier F q b r ≤ ψ x / tipBarrier F q b x := by
  let b := (E+1)/q
  have bp : 0<b := div_pos (by linarith) hq
  have ftip : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [fz] using ((hf.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have vtip (a : ℝ) : Tendsto (tipBarrier F q a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have g : ContinuousAt (fun r : ℝ => exp (-a*(∫ t in (0:ℝ)..r,F t))) 0 :=
      (((hf.integral_hasStrictDerivAt (0:ℝ) 0).hasDerivAt.const_mul (-a)).exp).continuousAt
    simpa only [tipBarrier,zero_mul] using tip.mul (g.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have wtip : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hz] using ((hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have lim := ((tendsto_const_nhds (x:=2*b*q)).add (dtip.const_mul (2*b))).sub ((ftip.pow 2).const_mul (b^2))
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), E < 2*b*q+2*b*d r-b^2*(F r)^2 := by
    apply lim.eventually_const_lt
    simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero,sub_zero]
    have h : b*q=E+1 := div_mul_cancel₀ _ hq.ne'
    linarith only [h,hE]
  have small' : ∀ᶠ r in 𝓝[>] (0:ℝ), E*(F r)^2<q^2 := by
    exact (show Tendsto (fun r => E*(F r)^2) (𝓝[>] (0:ℝ)) (𝓝 0) from by
      simpa using (ftip.pow 2).const_mul E).eventually_lt_const (sq_pos_of_pos hq)
  obtain ⟨t,ht,cut⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (small.and small')
  let R := min t (1/2)
  have rp : 0<R := lt_min ht (by norm_num)
  have ru : R<1 := (min_le_right ..).trans_lt (by norm_num : (1/2:ℝ)<1)
  refine ⟨b,R,bp,rp,ru,?_⟩
  intro x hx
  have inside {r : ℝ} (hr : r∈Ioc (0:ℝ) x) : r∈Ioo (0:ℝ) 1 := ⟨hr.1,(hr.2.trans hx.2).trans_lt ru⟩
  have pot (r) (hr : r∈Ioc (0:ℝ) x) : 0<q^2*(F r)⁻¹-E*F r := by
    have h := (cut (show r∈Ioc (0:ℝ) t from ⟨hr.1,hr.2.trans (hx.2.trans (min_le_left ..))⟩)).2
    apply (mul_pos_iff_of_pos_right (fp r hr.1)).mp
    simpa only [sub_mul,mul_assoc,inv_mul_cancel₀ (fp r hr.1).ne',mul_one,←sq] using
      (show 0<q^2*(F r)⁻¹*F r-E*F r*F r by rw [mul_assoc,inv_mul_cancel₀ (fp r hr.1).ne',mul_one]; nlinarith only [h])
  have cp (a r : ℝ) : 0<tipBarrier F q a r := mul_pos (exp_pos _) (exp_pos _)
  let C := fun a => ψ x/tipBarrier F q a x
  have Cp (a) : 0<C a := div_pos (hp _ (inside ⟨hx.1,le_rfl⟩)) (cp a x)
  let v := fun a => tipBarrier F q a
  let flux := fun a y => (q-a*(F y)^2)*v a y
  have eq (a) : C a*v a x=ψ x := div_mul_cancel₀ _ (cp a x).ne'
  have der (a y : ℝ) (hy : y∈Ioc (0:ℝ) x) := barrier_flux (q:=q) (b:=a) hf fp hy.1 (df _ (inside hy))
  let V := fun y => q^2*(F y)⁻¹-E*F y
  have lower := tip_comparison (R:=x) (p:=fun y => (F y)⁻¹) (u:=fun y => ψ y-C 0*v 0 y)
    (v:=fun y => η y-C 0*flux 0 y) (fun y h => inv_pos.mpr (fp y h.1))
    (hc.continuousOn.sub (continuousOn_const.mul fun y h => (der 0 y h).1.continuousAt.continuousWithinAt))
    (by simpa using wtip.sub ((vtip 0).const_mul (C 0))) (by change 0≤ψ x-C 0*v 0 x; rw [eq,sub_self])
    (fun y h => by
      convert (dψ _ (inside ⟨h.1,h.2.le⟩)).sub ((der 0 y ⟨h.1,h.2.le⟩).1.const_mul (C 0)) using 1
      dsimp only [flux,v]; ring)
    (fun y h hn => by
      have h' : y∈Ioc (0:ℝ) x := ⟨h.1,h.2.le⟩
      have lt := mul_lt_mul_of_pos_left (sub_neg.mp hn) (pot y h')
      have le : V y ≤ q^2*(F y)⁻¹ := sub_le_self _ (mul_nonneg hE (fp y h.1).le)
      have bound := mul_le_mul_of_nonneg_right le (mul_pos (Cp 0) (cp 0 y)).le
      refine ⟨_,?_,(dη _ (inside h')).sub ((der 0 y h').2.const_mul (C 0))⟩
      simp only [mul_zero,zero_mul,zero_pow (by decide : 2≠0),add_zero,sub_zero]
      dsimp only [V,v] at *
      nlinarith only [lt,bound])
  have upper := tip_comparison (R:=x) (p:=fun y => (F y)⁻¹) (u:=fun y => C b*v b y-ψ y)
    (v:=fun y => C b*flux b y-η y) (fun y h => inv_pos.mpr (fp y h.1))
    ((continuousOn_const.mul fun y h => (der b y h).1.continuousAt.continuousWithinAt).sub hc.continuousOn)
    (by simpa using ((vtip b).const_mul (C b)).sub wtip) (by change 0≤C b*v b x-ψ x; rw [eq,sub_self])
    (fun y h => by
      convert ((der b y ⟨h.1,h.2.le⟩).1.const_mul (C b)).sub (dψ _ (inside ⟨h.1,h.2.le⟩)) using 1
      dsimp only [flux,v]; ring)
    (fun y h hn => by
      have h' : y∈Ioc (0:ℝ) x := ⟨h.1,h.2.le⟩
      have lt := mul_lt_mul_of_pos_left (sub_neg.mp hn) (pot y h')
      have hb := (cut (show y∈Ioc (0:ℝ) t from ⟨h.1,h.2.le.trans (hx.2.trans (min_le_left ..))⟩)).1
      have le := mul_le_mul_of_nonneg_right hb.le (fp y h.1).le
      have bound := mul_le_mul_of_nonneg_right (sub_le_sub_left le (q^2*(F y)⁻¹)) (mul_pos (Cp b) (cp b y)).le
      refine ⟨_,?_,((der b y h').2.const_mul (C b)).sub (dη _ (inside h'))⟩
      dsimp only [v] at *
      nlinarith only [lt,bound])
  intro r hr
  have lo := sub_nonneg.mp (lower r hr)
  have hi := sub_nonneg.mp (upper r hr)
  constructor
  · have h := (le_div_iff₀ (cp 0 r)).mpr lo
    simpa [C,tipBarrier] using h
  · exact (div_le_iff₀ (cp b r)).mpr hi

end UV.FreeSlopeTip
