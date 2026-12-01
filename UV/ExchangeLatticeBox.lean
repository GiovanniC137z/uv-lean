import UV.SwitchedExchangeWindow

/-! Counting a sheared box on the actual three-dimensional reciprocal lattice.
The integer origin of its short side is allowed to move with both long coordinates. -/
noncomputable section
namespace UV.ClosedReturn
open Real UV.SectorPlane

private def gridSize (h w : ℝ) := ⌊w/h⌋₊
private def gridIndex {h w : ℝ} (a : ℝ) (i : Fin (gridSize h w)) : ℤ := ⌈a/h⌉ + (i:ℕ)

private theorem grid_mem {h w : ℝ} (hh : 0<h) (hw : 2*h≤w) (a : ℝ) (i : Fin (gridSize h w)) :
    a≤h*(gridIndex a i:ℝ) ∧ h*(gridIndex a i:ℝ)≤a+w := by
  have hi : (i:ℝ)+1≤w/h := by
    apply le_trans _ (Nat.floor_le (show 0≤w/h by apply div_nonneg _ hh.le; linarith))
    exact_mod_cast i.isLt
  have lo := Int.le_ceil (a/h)
  have up := Int.ceil_lt_add_one (a/h)
  simp only [gridIndex,Int.cast_add,Int.cast_natCast]
  constructor
  · have e := (div_le_iff₀ hh).mp lo
    nlinarith only [e,mul_nonneg hh.le (Nat.cast_nonneg (i:ℕ) (α:=ℝ))]
  · have e := mul_lt_mul_of_pos_right up hh
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at e
    nlinarith only [e,(le_div_iff₀ hh).mp hi]

private theorem grid_size_lower {h w : ℝ} (hh : 0<h) (hw : 2*h≤w) :
    w ≤ 2*h*(gridSize h w:ℝ) := by
  have x := Nat.lt_floor_add_one (w/h)
  have t : 2≤w/h := (le_div_iff₀ hh).mpr hw
  change _ ≤ 2*h*(⌊w/h⌋₊:ℝ)
  have z : w/h≤2*(⌊w/h⌋₊:ℝ) := by linarith
  nlinarith only [(div_le_iff₀ hh).mp z]

/-- In physical coordinates h·k, take the last two integer coordinates in
fixed intervals and the first in a translated interval of arbitrary center.
The lower bound is uniform in that translation, even for irrational slopes. -/
theorem sheared_lattice_box {h w₀ w₁ w₂ : ℝ} (hh : 0<h)
    (h₀ : 2*h≤w₀) (h₁ : 2*h≤w₁) (h₂ : 2*h≤w₂)
    (a₁ a₂ : ℝ) (a₀ : ℝ→ℝ→ℝ) :
    ∃ S : Finset OrderedHopWinding, w₀*w₁*w₂ ≤ (2*h)^3*(S.card:ℝ) ∧
    ∀ k∈S, let q := orderedTorusMomentum (fun _ => h) k
      q 0∈Set.Icc (a₀ (q 1) (q 2)) (a₀ (q 1) (q 2)+w₀) ∧
      q 1∈Set.Icc a₁ (a₁+w₁) ∧ q 2∈Set.Icc a₂ (a₂+w₂) := by
  classical
  let I := Fin (gridSize h w₀) × Fin (gridSize h w₁) × Fin (gridSize h w₂)
  let pack (i : I) : OrderedHopWinding :=
    let y := gridIndex a₁ i.2.1
    let z := gridIndex a₂ i.2.2
    ![gridIndex (a₀ (h*y) (h*z)) i.1,y,z]
  have inj : Function.Injective pack := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ eqn
    have y := congrFun eqn 1
    have z := congrFun eqn 2
    change ⌈a₁/h⌉+(j.val:ℤ)=⌈a₁/h⌉+(j'.val:ℤ) at y
    change ⌈a₂/h⌉+(k.val:ℤ)=⌈a₂/h⌉+(k'.val:ℤ) at z
    have jy : j=j' := Fin.ext (by exact_mod_cast add_left_cancel y)
    have kz : k=k' := Fin.ext (by exact_mod_cast add_left_cancel z)
    subst j'; subst k'
    have e := congrFun eqn 0
    change _ + (i.val:ℤ)=_+(i'.val:ℤ) at e
    have ix : i=i' := Fin.ext (by exact_mod_cast add_left_cancel e)
    rw [ix]
  let emb : I ↪ OrderedHopWinding := ⟨pack,inj⟩
  refine ⟨Finset.univ.map emb,?_,?_⟩
  · simp only [Finset.card_map,Finset.card_univ,I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have b₀ := grid_size_lower hh h₀
    have b₁ := grid_size_lower hh h₁
    have b₂ := grid_size_lower hh h₂
    have w₁pos : 0≤w₁ := by linarith
    have w₂pos : 0≤w₂ := by linarith
    apply (mul_le_mul (mul_le_mul b₀ b₁ w₁pos (by positivity)) b₂ w₂pos (by positivity)).trans_eq
    ring
  · intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    exact ⟨grid_mem hh h₀ _ i.1,grid_mem hh h₁ _ i.2.1,grid_mem hh h₂ _ i.2.2⟩

end UV.ClosedReturn
