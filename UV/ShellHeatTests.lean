import UV.ShellHeatWeak

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def N (n : ℕ) : ℝ := (n:ℝ)/2
theorem N_nonneg (n : ℕ) : 0 ≤ N n := by unfold N; positivity
def G (n : ℕ) (t q : ℝ) := t^(-N n) * exp (-q/(4*t))

theorem G_dt {t : ℝ} (ht : 0 < t) (q : ℝ) :
    HasDerivAt (fun t => G n t q) (G n t q * (-N n/t + q/(4*t^2))) t := by
  have h := (hasDerivAt_id' t).rpow_const (p:=-N n) (Or.inl ht.ne')
  have h' := ((hasDerivAt_const t (-q)).div ((hasDerivAt_id' t).const_mul 4) (by positivity)).exp
  convert h.mul h' using 1
  unfold G
  simp only [Pi.div_apply]
  rw [rpow_sub_one ht.ne']
  field_simp
  ring

theorem G_dx {t : ℝ} (_ht : 0 < t) (q : ℝ) :
    HasDerivAt (G n t) (-G n t q/(4*t)) q := by
  convert (((hasDerivAt_id' q).neg.div_const (4*t)).exp).const_mul (t^(-N n)) using 1
  unfold G
  simp only [Pi.neg_apply]
  ring

def gaussian (n : ℕ) {T δ : ℝ} (hδ : 0 < δ) : Test T where
  F s q := G n (T+δ-s) q
  time s q := G n (T+δ-s) q * (N n/(T+δ-s) - q/(4*(T+δ-s)^2))
  first s q := -G n (T+δ-s) q/(4*(T+δ-s))
  second s q := G n (T+δ-s) q/(4*(T+δ-s))^2
  dt s hs q := by
    have h : 0 < T+δ-s := by linarith [hs.2]
    convert (G_dt (n:=n) h q).comp s ((hasDerivAt_id' s).const_sub (T+δ)) using 1
    ring
  dx s hs q := G_dx (by linarith [hs.2]) q
  dxx s hs q := by
    have h : 0 < T+δ-s := by linarith [hs.2]
    convert (G_dx (n:=n) h q).neg.div_const (4*(T+δ-s)) using 1
    field_simp
  regular g hg := by
    have h : ∀ x ∈ (Icc 0 T ×ˢ (univ : Set ℝ)), 0 < T+δ-x.1 :=
      fun x hx => by linarith [hx.1.2]
    simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl <;> simp only [G] <;>
      fun_prop (disch := intro x hx; have := h x hx; positivity)

theorem Neumann.blur (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T) (hδ : 0 < δ) :
    G n (T+δ) (‖x-y‖^2) ≤ ∫ z, K.p T x z * G n δ (‖z-y‖^2) ∂μ n := by
  have hg (s) (hs : s ∈ Ioo 0 T) : 0 < T+δ-s := by linarith [hs.2]
  have A (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (_ : 0 ≤ q) :
      0 ≤ (gaussian n (T:=T) hδ).heat n s q := by
    have := hg s hs
    simp only [Test.heat,gaussian,N]
    apply le_of_eq
    field_simp
    ring
  have B' (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (_ : 0 ≤ q) :
      (gaussian n (T:=T) hδ).first s q ≤ 0 := by
    have := hg s hs
    simp only [gaussian,G]
    exact div_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity) (by positivity)
  simpa [gaussian] using K.lower_test hx hy ht _ A B'

def drift (n j : ℕ) : ℝ := 2*n+4*j
def momentTest (n j : ℕ) (T : ℝ) : Test T where
  F s q := (q+drift n j*(T-s))^(j+1)
  time s q := -drift n j*(j+1)*(q+drift n j*(T-s))^j
  first s q := (j+1)*(q+drift n j*(T-s))^j
  second s q := (j+1)*j*(q+drift n j*(T-s))^(j-1)
  dt s _ q := by
    convert ((((hasDerivAt_id' s).const_sub T).const_mul (drift n j)).const_add q).pow (j+1) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  dx s _ q := by
    convert ((hasDerivAt_id' q).add_const _).pow (j+1) using 1
    simp
  dxx s _ q := by
    convert (((hasDerivAt_id' q).add_const (drift n j*(T-s))).pow j).const_mul ((j:ℝ)+1) using 1
    ring
  regular g hg := by
    simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl <;> fun_prop

theorem Neumann.moment (hx : x ∈ B n) (ht : 0 < T) (j : ℕ) :
    (∫ z, K.p T x z * (‖z-x‖^2)^j ∂μ n) ≤ (drift n j)^j * T^j := by
  cases j with
  | zero => simpa using (K.mass T ht x hx).le
  | succ j =>
    have hh (s) (hs : s ∈ Ioo 0 T) : 0 ≤ drift n j*(T-s) := by
      exact mul_nonneg (by unfold drift; positivity) (sub_nonneg.mpr hs.2.le)
    have A (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (hq : 0 ≤ q) :
        (momentTest n j T).heat n s q ≤ 0 := by
      simp only [Test.heat,momentTest]
      let a := q+drift n j*(T-s)
      have ha : q ≤ a := le_add_of_nonneg_right (hh s hs)
      have hm : j*(q*a^(j-1)) ≤ (j:ℝ)*a^j := by
        by_cases hj : j = 0
        · simp [hj]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (hq.trans ha) _)).trans_eq
          (by rw [← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)])
      have hv := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*((j:ℝ)+1))
      unfold a at hv
      unfold drift at *
      linarith
    have B' (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (hq : 0 ≤ q) :
        0 ≤ (momentTest n j T).first s q := by
      have := hh s hs
      simp only [momentTest]
      positivity
    have H := K.upper_test hx hx ht _ A B'
    simp only [momentTest,sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero,
      zero_add,sub_zero,mul_pow] at H
    refine H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by unfold drift; positivity) ?_ _) (by positivity))
    simp [drift]

end UV.ShellHeat
