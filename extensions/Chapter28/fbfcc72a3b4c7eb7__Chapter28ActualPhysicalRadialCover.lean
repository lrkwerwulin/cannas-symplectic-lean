import CannasHarness.Chapter28ActualClosedLebesgueRefinement

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology
namespace CannasHarness.Chapter28ActualPhysicalRadialCover

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal finite ball cover with attained centers. Its radius
is chosen before any time labels; the same fourfold radius is
available about every attained value, not merely the centers. -/
structure ActualPhysicalLebesgueBallCover (P : Set V) (U : ι → Set V) where
  radius : ℝ
  pos : 0 < radius
  centers : Finset P
  covers : P ⊆ ⋃ i : ↥centers, ball (i.val.val : V) radius
  parent_room : ∀ x ∈ P, ∃ i, ball x (4 * radius) ⊆ U i

def ActualPhysicalLebesgueBallCover.window {P : Set V} {U : ι → Set V}
    (B : ActualPhysicalLebesgueBallCover P U) (i : ↥B.centers) : Set V :=
  ball (i.val.val : V) B.radius

omit [NormedSpace ℝ V] in
theorem exists_actualPhysicalLebesgueBallCover (P : Set V) (U : ι → Set V) (hP : IsCompact P)
    (ho : ∀ i, IsOpen (U i)) (hCover : P ⊆ ⋃ i, U i) :
    Nonempty (ActualPhysicalLebesgueBallCover P U) := by
  classical
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric hP ho hCover
  let r := δ/4
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hBall : P ⊆ ⋃ x : P, ball (x : V) r :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩
  obtain ⟨c,hc⟩ := hP.elim_finite_subcover (fun x : P ↦ ball (x : V) r) (fun _ ↦ isOpen_ball) hBall
  refine ⟨⟨r,hr,c,?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxz⟩
  · have h4 : 4*r=δ := by dsimp [r]; ring
    simpa only [h4] using hLeb

/-- The same literal straight contraction used for both attained
values and centers. Time is a real coordinate, not a discrete path
in an abstract nerve. -/
def actualPhysicalRadial (b : V) (u : ℝ) (x : V) : V := (1-u) • x + u • b

theorem actualPhysicalRadial_mem {P : Set V} {b x : V} (hP : Convex ℝ P) (hb : b ∈ P)
    (hx : x ∈ P) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    actualPhysicalRadial b u x ∈ P :=
  hP hx hb (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)

theorem actualPhysicalRadial_zero (b x : V) : actualPhysicalRadial b 0 x = x := by
  simp [actualPhysicalRadial]

theorem actualPhysicalRadial_one (b x : V) : actualPhysicalRadial b 1 x = b := by
  simp [actualPhysicalRadial]

theorem actualPhysicalRadial_dist_le (b x y : V) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    dist (actualPhysicalRadial b u x) (actualPhysicalRadial b u y) ≤ dist x y := by
  have h : actualPhysicalRadial b u x - actualPhysicalRadial b u y = (1-u) • (x-y) := by
    unfold actualPhysicalRadial
    module
  rw [dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [h₀])

theorem actualPhysicalRadial_dist_times (b x : V) (u v : ℝ) :
    dist (actualPhysicalRadial b u x) (actualPhysicalRadial b v x) = |u - v| * dist x b := by
  have h : actualPhysicalRadial b u x - actualPhysicalRadial b v x = (u-v) • (b-x) := by
    unfold actualPhysicalRadial
    module
  rw [dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,norm_sub_rev b x]

def actualPhysicalRadialAt (b : V) (m t : ℕ) (x : V) : V :=
  actualPhysicalRadial b ((t:ℝ)/(m:ℝ)) x

theorem actualPhysicalRadialAt_pos_le {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    0 ≤ (t:ℝ)/(m:ℝ) ∧ (t:ℝ)/(m:ℝ) ≤ 1 := by
  have he : (0:ℝ) < m := Nat.cast_pos.mpr hm
  exact ⟨div_nonneg (Nat.cast_nonneg _) he.le, (div_le_one he).mpr (Nat.cast_le.mpr ht)⟩

theorem actualPhysicalRadialAt_step_dist (b x : V) (m t : ℕ) (hm : 0 < m) :
    dist (actualPhysicalRadialAt b m t x) (actualPhysicalRadialAt b m (t+1) x) = dist x b/(m:ℝ) := by
  have h : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh : (t:ℝ)/(m:ℝ) - ((t+1:ℕ):ℝ)/(m:ℝ) = -(1/(m:ℝ)) := by
    rw [←sub_div,Nat.cast_add,Nat.cast_one,←neg_div]
    congr 1
    ring
  rw [actualPhysicalRadialAt,actualPhysicalRadialAt,actualPhysicalRadial_dist_times,hh,
    abs_neg,abs_of_nonneg (one_div_nonneg.mpr h.le),one_div,mul_comm,←div_eq_mul_inv]

/-- Fixed steps shared by all balls. The fourfold parent room is
certified at every discrete time with explicit spatial and temporal
estimates; labels at the terminal time all name the same window. -/
structure ActualPhysicalRadialLabels {P : Set V} {U : ι → Set V}
    (B : ActualPhysicalLebesgueBallCover P U) (b : V) where
  steps : ℕ
  positive : 0 < steps
  bound : ℝ
  bounds : ∀ x ∈ P, dist x b ≤ bound
  time_room : bound/(steps:ℝ) < B.radius
  label : ℕ → ↥B.centers → ι
  terminal_parent : ι
  terminal : ∀ i, label steps i = terminal_parent
  room : ∀ t ≤ steps, ∀ i, ball (actualPhysicalRadialAt b steps t (i.val.val : V))
    (4*B.radius) ⊆ U (label t i)

theorem exists_actualPhysicalRadialLabels {P : Set V} {U : ι → Set V}
    (B : ActualPhysicalLebesgueBallCover P U) (hP : IsCompact P) (hConv : Convex ℝ P)
    (b : V) (hb : b ∈ P) :
    Nonempty (ActualPhysicalRadialLabels B b) := by
  classical
  obtain ⟨C,hC⟩ := hP.isBounded.subset_closedBall b
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C/B.radius))
  have hmR : (0:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm0 : 0 < m := Nat.cast_pos.mp hmR
  have hCR : C/(m:ℝ) < B.radius := by
    apply (div_lt_iff₀ hmR).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ B.pos).mp ((le_max_right _ _).trans_lt hm)
  have hO (t : ℕ) (i : ↥B.centers) (ht : t ≤ m) :
      ∃ j, ball (actualPhysicalRadialAt b m t (i.val.val : V)) (4*B.radius) ⊆ U j :=
    B.parent_room _ (actualPhysicalRadial_mem hConv hb i.val.property
      (actualPhysicalRadialAt_pos_le hm0 ht).1 (actualPhysicalRadialAt_pos_le hm0 ht).2)
  obtain ⟨j₀,hj₀⟩ := B.parent_room b hb
  let f (t : ℕ) (i : ↥B.centers) : ι :=
    if t = m then j₀ else if ht : t ≤ m then (hO t i ht).choose else j₀
  refine ⟨⟨m,hm0,C,fun x hx ↦ mem_closedBall.mp (hC hx),hCR,f,j₀,fun i ↦ ?_,?_⟩⟩
  · simp [f]
  · intro t ht i
    by_cases he : t = m
    · subst t
      have ee : actualPhysicalRadialAt b m m (i.val.val : V) = b := by
        rw [actualPhysicalRadialAt,div_self hmR.ne',actualPhysicalRadial_one]
      simpa only [f,if_pos rfl,ee] using hj₀
    · simpa only [f,if_neg he,dif_pos ht] using (hO t i ht).choose_spec

theorem ActualPhysicalRadialLabels.window_into_initial_parent {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V}
    (L : ActualPhysicalRadialLabels B b) (i : ↥B.centers) :
    B.window i ⊆ U (L.label 0 i) := by
  intro x hx
  have h0 : actualPhysicalRadialAt b L.steps 0 (i.val.val : V) = i.val.val := by
    rw [actualPhysicalRadialAt,Nat.cast_zero,zero_div,actualPhysicalRadial_zero]
  have hRoom := L.room 0 (Nat.zero_le _) i
  rw [h0] at hRoom
  apply hRoom
  exact mem_ball.mpr ((mem_ball.mp hx).trans (by linarith only [B.pos]))

/-- One true attained value in a refined window supplies the SAME
true point of the original range in both adjacent parent labels.
The second parent uses a strict two-radius estimate, leaving part
of the original four-radius room unused. -/
theorem ActualPhysicalRadialLabels.two_parent_witness {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b q : V}
    (L : ActualPhysicalRadialLabels B b) (hP : Convex ℝ P) (hb : b ∈ P)
    {t : ℕ} (ht : t < L.steps) (i : ↥B.centers) (hq : q ∈ P) (hqi : q ∈ B.window i) :
    actualPhysicalRadialAt b L.steps t q ∈ P ∧
      actualPhysicalRadialAt b L.steps t q ∈ U (L.label t i) ∧
      actualPhysicalRadialAt b L.steps t q ∈ U (L.label (t+1) i) := by
  let x := (i.val.val : V)
  let D := actualPhysicalRadialAt b L.steps
  have H := actualPhysicalRadialAt_pos_le L.positive ht.le
  have hR₀ : dist (D t q) (D t x) < B.radius :=
    (actualPhysicalRadial_dist_le b q x H.1 H.2).trans_lt (mem_ball.mp hqi)
  have hR₁ : dist (D t x) (D (t+1) x) < B.radius := by
    dsimp only [D]
    rw [actualPhysicalRadialAt_step_dist b x _ _ L.positive]
    exact (div_le_div_of_nonneg_right (L.bounds x i.val.property) (Nat.cast_nonneg _)).trans_lt L.time_room
  have hR₂ : dist (D t q) (D (t+1) x) < 2*B.radius :=
    (dist_triangle _ (D t x) _).trans_lt (by linarith only [hR₀,hR₁])
  refine ⟨actualPhysicalRadial_mem hP hb hq H.1 H.2,
    L.room t ht.le i (mem_ball.mpr (hR₀.trans (by linarith only [B.pos]))),
    L.room (t+1) ht i (mem_ball.mpr (hR₂.trans (by linarith only [B.pos])))⟩

#print axioms exists_actualPhysicalLebesgueBallCover
#print axioms actualPhysicalRadial_dist_le
#print axioms actualPhysicalRadialAt_step_dist
#print axioms exists_actualPhysicalRadialLabels
#print axioms ActualPhysicalRadialLabels.window_into_initial_parent
#print axioms ActualPhysicalRadialLabels.two_parent_witness
end CannasHarness.Chapter28ActualPhysicalRadialCover
