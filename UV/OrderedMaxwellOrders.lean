import UV.OrderedMaxwellSource

/-! Fixed-order proper coefficients of the per-volume source. Labels are
retained, with path and internal Gaussian factorials. The external labels
are distinguished and therefore carry no further symmetry factor. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped Classical
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

variable {n p : ℕ}

theorem routed_contraction (L : Word p n) (hp : proper L) (r : OrderedGraphProbe n)
    (P : OrderedGraphVertices n → OrderedTwoBandPath) (a : ℝ) (k : OSFourSpace)
    (q : (tree L hp).Chord → OSFourSpace) (x : OrderedGraphVertices n → OSFourSpace) :
    let R := fun v => (P v).translate (orderedPhotonChart (x v))
    let B := tree L hp
    r.factor R a k * frequencyWeight a R L (B.flow (r.injection (-k)) q) =
      (((2*Real.pi)^(-4:ℤ):ℝ):ℂ)^p *
        (r.factor P a k * orderedGraphSewing (src L) (dst L) B (channels L) P a (r.injection (-k)) q) := by
  intro R B
  simp only [frequencyWeight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [mul_left_comm]
  exact congrArg (_ * ·) (translate_cancel (src L) (dst L) B (channels L) r P a k q x)

abbrev Diagram (p : ℕ) := {x : (n : Fin (p+1)) × Word p n.val // proper x.2}

abbrev PairDiagram (p : ℕ) := (d : Diagram p) ×
  OrderedGraphVertices d.val.1.val × OrderedGraphVertices d.val.1.val

/-- Nothing is cut off by the finite owner range. The grounded vertex is
included even in the single-path case with arbitrarily many self-pairs. -/
def diagram (L : Word p n) (hp : proper L) : Diagram p :=
  ⟨⟨⟨n,Nat.lt_succ_of_le (order_cap L hp)⟩,L⟩,hp⟩

def amplitude (d : Diagram p) (r : OrderedGraphProbe d.val.1.val) (m σ g a : ℝ)
    (k : OSFourSpace) :=
  joint (src d.val.2) (dst d.val.2) (tree d.val.2 d.property) (channels d.val.2) r m σ g a k

def symmetry (d : Diagram p) : ℂ :=
  (-1:ℂ)^p / (2^p * (p.factorial:ℂ) * ((d.val.1.val+1).factorial:ℂ)) *
    (((2*Real.pi)^(-4:ℤ):ℝ):ℂ) ^ (Fintype.card (tree d.val.2 d.property).Chord)

theorem graph_absolute {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0<a)
    (d : Diagram p) (r : OrderedGraphProbe d.val.1.val) (k : OSFourSpace) :
    let F := amplitude d r m σ g a k
    (∀ N, Integrable (F N)) ∧ Summable (fun N => ∫ z, ‖F N z‖) ∧
      Summable (fun N => ∫ z, F N z) := by
  intro F
  obtain ⟨_,_,h⟩ := all_paths (src d.val.2) (dst d.val.2) (tree d.val.2 d.property)
    (channels d.val.2) (r.degree p) hσ hg ha
  obtain ⟨hi,hs,_⟩ := h k r (by rw [Fintype.card_fin])
  exact ⟨hi,hs,Summable.of_norm (hs.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _))⟩

def vacuumOrder (p : ℕ) (m σ g a : ℝ) :=
  ∑ d : Diagram p, symmetry d * ∑' N, ∫ z, amplitude d .vacuum m σ g a 0 N z

def polarizationOrder (p : ℕ) (m σ g a : ℝ) (e f : UnitVector Spatial) (k : OSFourSpace) :=
  ∑ d : PairDiagram p, (-symmetry d.1) * ∑' N, ∫ z,
    amplitude d.1 (.pair d.2.1 d.2.2 e f) m σ g a k N z

/-- Each Gaussian pair contributes two powers of the charge. The two
external variations supply the other two powers and the sign (-i)^2.
The same constant works for all choices of unit transverse frame. -/
theorem two_point_order_soft (p : ℕ) {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0<a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : OSFourSpace) (e f : UnitVector Spatial),
      ‖polarizationOrder p m σ g a e f k‖ ≤
        C * ((orderedPhotonChart k).1^2 + ‖(orderedPhotonChart k).2‖^2) := by
  choose C hC hc using fun d : PairDiagram p =>
    all_paths (src d.1.val.2) (dst d.1.val.2) (tree d.1.val.2 d.1.property)
      (channels d.1.val.2) (2*p+2) hσ hg ha
  refine ⟨∑ d : PairDiagram p, ‖symmetry d.1‖ * C d,
    sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (hC d),?_⟩
  intro k e f
  unfold polarizationOrder
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d _
  rw [norm_mul,norm_neg,mul_assoc,mul_comm (C d)]
  exact mul_le_mul_of_nonneg_left
    (hc d k (.pair d.2.1 d.2.2 e f) (by simp [OrderedGraphProbe.degree])).2.2.2 (norm_nonneg _)

end UV.OrderedMaxwell
