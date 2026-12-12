import CannasHarness.Chapter19ActualHW14PiecewiseLength
import CannasHarness.Chapter19ActualHW14MinimizingEquivalence
import Mathlib.Data.Fin.VecNotation

/-! HW14 (5) with the full piecewise smooth competitors in §4.3. The
distance is the infimum of the original lengths, not an infimum
restricted to smooth curves. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

def BookPiecewiseSmoothPath (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin (n+1) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
    ∀ i : Fin n, ContMDiffOn IR IE ∞ γ (Icc (t i.castSucc) (t i.succ))

def bookRiemannianDistance (G : SmoothRiemannianMetric E M) (a b : ℝ) (p q : M) : ℝ :=
  sInf {r | ∃ δ : ℝ → M, δ a = p ∧ δ b = q ∧ BookPiecewiseSmoothPath (E := E) δ a b ∧
    r = bookArcLength G δ a b}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold IE ∞ M] in
theorem bookSmooth_is_piecewise {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) : BookPiecewiseSmoothPath (E := E) γ a b := by
  let t : Fin 2 → ℝ := ![a,b]
  have hmon : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact hab
  refine ⟨1,t,hmon,rfl,rfl,?_⟩
  intro i
  have he : i = 0 := Subsingleton.elim _ _
  subst i
  exact hγ

theorem homework14_smooth_action_minimum_le_every_piecewise_length
    (G : SmoothRiemannianMetric E M) {a b : ℝ} (hab : a < b) {p q : M} {γ δ : ℝ → M}
    (hγ : BookSmoothEndpointPath (E := E) γ a b p q) (hmin : BookSmoothActionMinimum G γ a b p q)
    (hδa : δ a = p) (hδb : δ b = q) (hδ : BookPiecewiseSmoothPath (E := E) δ a b) :
    bookArcLength G γ a b ≤ bookArcLength G δ a b := by
  obtain ⟨n,t,hmon,ha,hb,hs⟩ := hδ
  obtain ⟨α,hα,hαa,hαb,_,_,hL⟩ := exists_book_flattened_finite_partition G δ t hmon hs
  have hL' := bookArcLength_from_every_piecewise_smooth_partition G δ t hmon hs
  have hEq := hL.trans hL'.symm
  rw [ha,hb] at hEq
  have hαa' : α a = δ a := by simpa only [ha] using hαa
  have hαb' : α b = δ b := by simpa only [hb] using hαb
  have hadm : BookSmoothEndpointPath (E := E) α a b p q :=
    ⟨hαa'.trans hδa,hαb'.trans hδb,hα.contMDiffOn⟩
  rw [← hEq]
  exact homework14_action_minimum_implies_length_minimum G hab hγ hmin α hadm

/-- The smooth action minimizer attains the literal Riemannian distance
with all piecewise-smooth competitors, giving the minimizing geodesic. -/
theorem homework14_action_minimizer_attains_riemannian_distance
    (G : SmoothRiemannianMetric E M) {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (hγ : BookSmoothEndpointPath (E := E) γ a b p q) (hmin : BookSmoothActionMinimum G γ a b p q) :
    bookArcLength G γ a b = bookRiemannianDistance G a b p q := by
  let S := {r | ∃ δ : ℝ → M, δ a = p ∧ δ b = q ∧ BookPiecewiseSmoothPath (E := E) δ a b ∧
    r = bookArcLength G δ a b}
  have hγS : bookArcLength G γ a b ∈ S :=
    ⟨γ,hγ.1,hγ.2.1,bookSmooth_is_piecewise hab hγ.2.2,rfl⟩
  have hLB : BddBelow S := ⟨0,by
    rintro r ⟨δ,_,_,_,rfl⟩
    exact bookArcLength_nonneg G δ hab.le⟩
  change bookArcLength G γ a b = sInf S
  exact le_antisymm
    (le_csInf ⟨_,hγS⟩ (by
      rintro r ⟨δ,hδa,hδb,hδ,rfl⟩
      exact homework14_smooth_action_minimum_le_every_piecewise_length G hab hγ hmin hδa hδb hδ))
    (csInf_le hLB hγS)

theorem homework14_action_minimum_iff_constant_speed_and_distance
    (G : SmoothRiemannianMetric E M) {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (hγ : BookSmoothEndpointPath (E := E) γ a b p q) :
    BookSmoothActionMinimum G γ a b p q ↔
      (∃ k : ℝ, EqOn (bookSpeed G γ a b) (fun _ => k) (Icc a b)) ∧
        bookArcLength G γ a b = bookRiemannianDistance G a b p q := by
  constructor
  · intro hmin
    exact ⟨((homework14_action_minimum_iff_speed_and_length G hab hγ).1 hmin).1,
      homework14_action_minimizer_attains_riemannian_distance G hab hγ hmin⟩
  · rintro ⟨hs,hd⟩
    apply (homework14_action_minimum_iff_speed_and_length G hab hγ).2
    refine ⟨hs,?_⟩
    intro δ hδ
    rw [hd]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro r ⟨σ,_,_,_,rfl⟩
      exact bookArcLength_nonneg G σ hab.le
    · exact ⟨δ,hδ.1,hδ.2.1,bookSmooth_is_piecewise hab hδ.2.2,rfl⟩

#print axioms homework14_smooth_action_minimum_le_every_piecewise_length
#print axioms homework14_action_minimizer_attains_riemannian_distance
#print axioms homework14_action_minimum_iff_constant_speed_and_distance

end CannasHarness.Smooth.Ch19HW14
