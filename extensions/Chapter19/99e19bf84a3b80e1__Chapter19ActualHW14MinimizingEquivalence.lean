import CannasHarness.Chapter19ActualHW14ActionApproximation

/-! Original HW14 (5) and (6), bounded to the actual smooth competitors
in the fixed-endpoint variational problem. Vanishing velocities on a
competitor are allowed; regularizations are genuine smooth paths. The
comparison with the separate piecewise-smooth distance is not assumed. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

def BookSmoothEndpointPath (γ : ℝ → M) (a b : ℝ) (p q : M) : Prop :=
  γ a = p ∧ γ b = q ∧ ContMDiffOn IR IE ∞ γ (Icc a b)

def BookSmoothActionMinimum (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    (a b : ℝ) (p q : M) : Prop :=
  ∀ δ, BookSmoothEndpointPath (E := E) δ a b p q → bookAction G γ a b ≤ bookAction G δ a b

def BookSmoothLengthMinimum (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    (a b : ℝ) (p q : M) : Prop :=
  ∀ δ, BookSmoothEndpointPath (E := E) δ a b p q → bookArcLength G γ a b ≤ bookArcLength G δ a b

theorem bookAction_min_le_competitor_length_square_at_limit (G : SmoothRiemannianMetric E M)
    {a b : ℝ} (hab : a < b) {p q : M} {γ δ : ℝ → M}
    (hmin : BookSmoothActionMinimum G γ a b p q)
    (hδ : BookSmoothEndpointPath (E := E) δ a b p q) :
    bookAction G γ a b ≤ (bookArcLength G δ a b)^2/(b-a) := by
  let L := bookArcLength G δ a b
  let T := b-a
  let f := fun ε : ℝ => (L+T*ε)^2/T
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (L^2/T)) := by
    simpa [f] using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  obtain ⟨τ,ha,hb,hτ,hq⟩ :=
    exists_reparam_action_approaches_length_square G hab hδ.2.2 (show 0 < ε from hε)
  have hAdm : BookSmoothEndpointPath (E := E) (δ ∘ τ) a b p q := by
    refine ⟨?_,?_,hτ⟩
    · simpa only [Function.comp_apply,ha] using hδ.1
    · simpa only [Function.comp_apply,hb] using hδ.2.1
  exact (hmin (δ ∘ τ) hAdm).trans hq

theorem homework14_action_minimum_implies_length_minimum (G : SmoothRiemannianMetric E M)
    {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (hγ : BookSmoothEndpointPath (E := E) γ a b p q) (hmin : BookSmoothActionMinimum G γ a b p q) :
    BookSmoothLengthMinimum G γ a b p q := by
  intro δ hδ
  have h := (bookAction_ge_length_squared G hab hγ.2.2).1.trans
    (bookAction_min_le_competitor_length_square_at_limit G hab hmin hδ)
  exact (sq_le_sq₀ (bookArcLength_nonneg G γ hab.le) (bookArcLength_nonneg G δ hab.le)).1
    ((div_le_div_iff_of_pos_right (sub_pos.mpr hab)).1 h)

theorem homework14_action_minimum_iff_speed_and_length (G : SmoothRiemannianMetric E M)
    {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (hγ : BookSmoothEndpointPath (E := E) γ a b p q) :
    BookSmoothActionMinimum G γ a b p q ↔
      (∃ k : ℝ, EqOn (bookSpeed G γ a b) (fun _ => k) (Icc a b)) ∧
        BookSmoothLengthMinimum G γ a b p q := by
  have hT : 0 < b-a := sub_pos.mpr hab
  have hsharp := bookAction_ge_length_squared G hab hγ.2.2
  constructor
  · intro hh
    have h := bookAction_min_le_competitor_length_square_at_limit G hab hh hγ
    exact ⟨⟨_,hsharp.2.1 (le_antisymm h hsharp.1)⟩,
      homework14_action_minimum_implies_length_minimum G hab hγ hh⟩
  · rintro ⟨⟨k,hk⟩,hL⟩ δ hδ
    have hkeq : bookArcLength G γ a b/(b-a) = k := by
      rw [bookArcLength_of_constant_speed G γ hab.le hk]
      field_simp [hT.ne']
    have ha := hsharp.2.2 (by simpa only [hkeq] using hk)
    rw [ha]
    exact (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (bookArcLength_nonneg G γ hab.le) (bookArcLength_nonneg G δ hab.le)).2
        (hL δ hδ)) hT.le).trans (bookAction_ge_length_squared G hab hδ.2.2).1

#print axioms bookAction_min_le_competitor_length_square_at_limit
#print axioms homework14_action_minimum_implies_length_minimum
#print axioms homework14_action_minimum_iff_speed_and_length

end CannasHarness.Smooth.Ch19HW14
