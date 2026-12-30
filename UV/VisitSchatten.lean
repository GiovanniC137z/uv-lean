import UV.VisitFiniteModes

/-! Real Schatten weights via approximation numbers. Only a finite total
number of arrows is used. This argument neither rounds the weights nor
requires a common singular basis. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

/-- The (n+1)-st approximation number. On Hilbert spaces these are the
singular values, counted with multiplicity and followed by zeros. -/
def approxNo (T : H →L[ℂ] K) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F, RankBound n F ∧ r = ‖T - F‖}

/-- The standard approximation-number definition of S_{1/w} when w > 0.
At zero weight T is an arbitrary bounded operator. -/
def Schatten (w : ℝ) (T : H →L[ℂ] K) : Prop :=
  0 < w → Summable (fun n => approxNo T n ^ w⁻¹)

variable {A B : X → H →L[ℂ] K} {D : X → K →L[ℂ] G} {w v z : ℝ}

omit [CompleteSpace H] [CompleteSpace K] in
theorem approxNo_zero_mem (T : H →L[ℂ] K) (n : ℕ) :
    ‖T‖ ∈ {r : ℝ | ∃ F, RankBound n F ∧ r = ‖T - F‖} := ⟨0,.zero,by simp⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem approxNo_nn (T : H →L[ℂ] K) (n : ℕ) : 0 ≤ approxNo T n := by
  refine le_csInf ⟨_,approxNo_zero_mem T n⟩ ?_
  rintro r ⟨F,_,rfl⟩
  exact norm_nonneg _

omit [CompleteSpace H] [CompleteSpace K] in
theorem approxNo_best (T : H →L[ℂ] K) (n : ℕ) {F} (h : RankBound n F) :
    approxNo T n ≤ ‖T - F‖ := by
  refine csInf_le ⟨0,?_⟩ ⟨F,h,rfl⟩
  rintro r ⟨G,_,rfl⟩
  exact norm_nonneg _

omit [CompleteSpace H] [CompleteSpace K] in
theorem approxNo_mono (T : H →L[ℂ] K) : Antitone (approxNo T) := by
  intro m n le
  refine le_csInf ⟨_,approxNo_zero_mem T m⟩ ?_
  rintro r ⟨F,⟨W,fd,h,mem⟩,rfl⟩
  exact approxNo_best T n ⟨W,fd,h.trans le,mem⟩

/-- Uniform approximants of rank O(2^n) and residual norm at most C m_n^w.
The scale can vary between factors, since pointwise maximum preserves it. -/
def Dyadic (l : Filter X) (o : X) (w : ℝ) (A : X → H →L[ℂ] K) : Prop :=
  ∃ (k : ℕ) (C : ℝ) (m : ℕ → ℝ), 0 ≤ C ∧ (∀ n, 0 < m n ∧ m n ≤ 1) ∧
    Summable (fun n => (2:ℝ)^n * m n) ∧
    ∀ n, ∃ F, Modes l o (k * 2^n) F ∧ ∀ x, ‖A x - F x‖ ≤ C * m n ^ w

private theorem geometric_slack : Summable (fun n : ℕ => (2:ℝ)^n * (1/4:ℝ)^n) := by
  simp_rw [←mul_pow]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem Dyadic.bounded {C : ℝ} (c : 0 ≤ C) (h : ∀ x, ‖A x‖ ≤ C) : Dyadic l o 0 A := by
  refine ⟨0,C,fun n => (1/4:ℝ)^n,c,fun n => ⟨by positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩,geometric_slack,?_⟩
  intro n
  refine ⟨fun _ => 0,RankBound.zero.modes,fun x => ?_⟩
  simpa using h x

theorem Dyadic.zero : Dyadic l o w (fun _ => (0 : H →L[ℂ] K)) :=
  ⟨0,0,fun n => (1/4:ℝ)^n,le_rfl,fun _ => ⟨by positivity,pow_le_one₀ (by norm_num)
    (by norm_num)⟩,geometric_slack,fun _ => ⟨_,RankBound.zero.modes,by simp⟩⟩

/-- Cauchy condensation supplies an envelope even if the infimum is zero.
The geometric slack is only used to choose finite-rank approximants. -/
theorem Schatten.dyadic {T : H →L[ℂ] K} (ht : Schatten w T) (hw : 0 ≤ w) (sm : ‖T‖ ≤ 1) :
    Dyadic l o w (fun _ => T) := by
  rcases hw.eq_or_lt with e|p
  · subst w; exact .bounded (by norm_num : (0:ℝ) ≤ 1) (fun _ => sm)
  let a n := approxNo T n ^ w⁻¹
  have nonneg (n) : 0 ≤ a n := Real.rpow_nonneg (approxNo_nn _ _) _
  have dec : Antitone a := fun _ _ le =>
    Real.rpow_le_rpow (approxNo_nn _ _) (approxNo_mono T le) (by positivity)
  have small (n) : a n ≤ 1 := by
    have h : approxNo T n ≤ 1 := (show approxNo T n ≤ ‖T‖ by
      simpa using approxNo_best T n (.zero : RankBound n (0 : H →L[ℂ] K))).trans sm
    exact Real.rpow_le_one (approxNo_nn _ _) h (by positivity)
  have ss := (summable_condensed_iff_of_nonneg nonneg (fun _ _ _ le => dec le)).mpr (ht p)
  let m (n : ℕ) := (a (2^n) + (1/4:ℝ)^n)/2
  refine ⟨1,2^w,m,by positivity,fun n => ?_,?_,?_⟩
  · have := nonneg (2^n)
    have hs := small (2^n)
    have hq : (1/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [m]
    exact ⟨by positivity,by linarith⟩
  · apply ((ss.add geometric_slack).mul_right (1/2:ℝ)).congr
    intro n; dsimp only [m]; ring
  · intro n
    have slack : approxNo T (2^n) < (2:ℝ)^w * m n^w := by
      have hn := nonneg (2^n)
      have pos : 0 < (1/4:ℝ)^n := by positivity
      rw [← Real.mul_rpow (by norm_num) (show 0 ≤ m n from by dsimp [m]; positivity)]
      have he : (a (2^n))^w = approxNo T (2^n) := Real.rpow_inv_rpow (approxNo_nn _ _) p.ne'
      exact he.symm.trans_lt (Real.rpow_lt_rpow hn (by dsimp only [m]; linarith) p)
    obtain ⟨_,⟨F,hr,rfl⟩,hf⟩ := exists_lt_of_csInf_lt ⟨_,approxNo_zero_mem T (2^n)⟩ slack
    exact ⟨fun _ => F, by simpa only [one_mul] using hr.modes (l:=l) (o:=o),fun _ => hf.le⟩

private theorem max_scale {p q : ℕ → ℝ} (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (sp : Summable (fun i => (2:ℝ)^i * p i)) (sq : Summable (fun i => (2:ℝ)^i * q i)) :
    (∀ i, 0 < max (p i) (q i) ∧ max (p i) (q i) ≤ 1) ∧
      Summable (fun i => (2:ℝ)^i * max (p i) (q i)) := by
  have hn i := (hp i).1.trans_le (le_max_left (p i) (q i))
  refine ⟨fun i => ⟨hn i,max_le (hp i).2 (hq i).2⟩,
    (sp.add sq).of_nonneg_of_le (fun i => mul_nonneg (by positivity) (hn i).le) fun i => ?_⟩
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (hq i).1.le)
    (le_add_of_nonneg_left (hp i).1.le)) (by positivity)

omit [CompleteSpace H] [CompleteSpace K] in
theorem Dyadic.add (a : Dyadic l o w A) (b : Dyadic l o w B) (hw : 0 ≤ w) :
    Dyadic l o w (fun x => A x + B x) := by
  obtain ⟨i,C,p,c,hp,sp,f⟩ := a
  obtain ⟨j,D,q,d,hq,sq,g⟩ := b
  obtain ⟨h,s⟩ := max_scale hp hq sp sq
  refine ⟨i+j,C+D,_,add_nonneg c d,h,s,fun n => ?_⟩
  obtain ⟨F,rf,ef⟩ := f n
  obtain ⟨G,rg,eg⟩ := g n
  refine ⟨_,by rw [add_mul]; exact rf.add rg,fun x => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((ef x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp n).1.le (le_max_left ..) hw) c))
    ((eg x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hq n).1.le (le_max_right ..) hw) d)))

/-- The product estimate uses AB - [FB + (A-F)G] = (A-F)(B-G).
The errors multiply, but the ranks only add. -/
theorem Dyadic.comp (d : Dyadic l o v D) (a : Dyadic l o w A)
    (ds : StrongPair l o D) (as' : StrongPair l o A)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (le : z ≤ v + w) :
    Dyadic l o z (fun x => (D x).comp (A x)) := by
  obtain ⟨i,C,p,c,hp,sp,f⟩ := d
  obtain ⟨j,E,q,e,hq,sq,g⟩ := a
  obtain ⟨h,s⟩ := max_scale hp hq sp sq
  refine ⟨i+j,C*E,_,mul_nonneg c e,h,s,fun n => ?_⟩
  obtain ⟨F,rf,ef⟩ := f n
  obtain ⟨G,rg,eg⟩ := g n
  refine ⟨fun x => (F x).comp (A x) + (D x - F x).comp (G x),
    by rw [add_mul]; exact (rf.pre as').add (rg.post (ds.sub rf.strong)),fun x => ?_⟩
  let M := max (p n) (q n)
  have he : (D x).comp (A x) - ((F x).comp (A x) + (D x - F x).comp (G x)) =
      (D x - F x).comp (A x - G x) := by
    ext y; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,map_sub]; abel
  rw [he]
  have b₁ : ‖D x - F x‖ ≤ C * M^v := (ef x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp n).1.le (le_max_left ..) hv) c)
  have b₂ : ‖A x - G x‖ ≤ E * M^w := (eg x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hq n).1.le (le_max_right ..) hw) e)
  refine ((ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul b₁ b₂ (norm_nonneg _) ((norm_nonneg _).trans b₁))).trans ?_
  rw [mul_mul_mul_comm,←Real.rpow_add (h n).1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (h n).1 (h n).2 le)
    (mul_nonneg c e)

end UV.VisitCycle
