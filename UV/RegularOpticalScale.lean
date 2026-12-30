import UV.RegularOptical

noncomputable section
open Real Set
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


open Filter

/-- The slopes can be fixed once, uniformly on the initial collar. -/
theorem slopes {m M : ℝ} (hm : 0<m)
    (bounds : ∀ r∈Ioo 0 b,m≤P r ∧ P r≤M ∧ |D r|≤M)
    (hmM : m≤M) :
    ∃ l L : ℝ,0<l ∧ l<L ∧ ∀ᶠ k : ℝ in atTop,
      ∀ r∈Ioo 0 b, M-P r*L^2+L*D r/k<0 ∧
        0<m-P r*l^2+l*D r/k ∧ 0<m-P r*l^2-l*D r/k := by
  have hM := hm.trans_le hmM
  let l := sqrt (m/(2*M))
  let L := sqrt (2*M/m)
  have il : 0<l := by unfold l;positivity
  have iL : 0<L := by unfold L;positivity
  have sl : M*l^2=m/2 := by rw [show l^2=_ from sq_sqrt (show 0≤m/(2*M) by positivity)];field_simp
  have sL : m*L^2=2*M := by rw [show L^2=_ from sq_sqrt (show 0≤2*M/m by positivity)];field_simp
  have hlt : l<L := by
    have h1 : l^2<1 := (mul_lt_mul_iff_right₀ hM).mp (by linarith)
    have h2 : 1<L^2 := (mul_lt_mul_iff_right₀ hm).mp (by linarith)
    nlinarith
  refine ⟨l,L,il,hlt,?_⟩
  filter_upwards [eventually_gt_atTop (2*L*M/m)] with k hk
  have kp : 0<k := lt_trans (by positivity) hk
  have h : L*M/k<m/2 := (div_lt_iff₀ kp).mpr (by linarith [(div_lt_iff₀ hm).mp hk])
  intro r hr
  obtain ⟨a,c,g⟩ := bounds r hr
  have small (x : ℝ) (hx : 0<x) (hX : x≤L) : |x*D r/k|<m/2 := by
    rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos kp]
    exact lt_of_le_of_lt (by gcongr) h
  have lo := (abs_lt.mp (small l il hlt.le))
  have hi := (abs_lt.mp (small L iL le_rfl)).2
  have hb := mul_le_mul_of_nonneg_right a (sq_nonneg L)
  have hc := mul_le_mul_of_nonneg_right c (sq_nonneg l)
  constructor
  · linarith
  constructor <;> linarith

end UV.OpticalCollar
