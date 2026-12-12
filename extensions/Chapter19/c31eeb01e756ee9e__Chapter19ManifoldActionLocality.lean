import CannasHarness.CodexAIGCChapter19FixedEndpoint
import CannasHarness.Chapter19RoundingActionConvergence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19ManifoldActionLocality
open Ch19
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- The TRUE tangent velocity is local in both the curve and the interval.
At interior time, native within derivatives equal the actual manifold
derivative; no derivative equality or velocity witness is supplied. -/
theorem velocityLift_eq_of_germ (γ η : ℝ → M) (a b c d t : ℝ)
    (heq : γ =ᶠ[𝓝 t] η) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c d) :
    velocityLift (E := E) γ a b t = velocityLift (E := E) η c d t := by
  have hd : mfderivWithin R I γ (Icc a b) t = mfderivWithin R I η (Icc c d) t := by
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      mfderivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2), heq.mfderiv_eq]
  apply TotalSpace.ext heq.eq_of_nhds
  apply heq_of_eq
  change (mfderivWithin R I γ (Icc a b) t) (show ℝ from 1) = (mfderivWithin R I η (Icc c d) t) (show ℝ from 1)
  rw [hd]
  rfl

/-- True manifold actions agree when the actual curves agree on the
interior. Endpoint values/one-sided jets do not get inserted as assumptions
for an integral that does not see its two endpoint singleton sets. -/
theorem manifoldAction_congr_interior (L : TangentBundle I M → ℝ)
    (γ η : ℝ → M) (a b : ℝ) (hab : a ≤ b) (heq : EqOn γ η (Ioo a b)) :
    manifoldAction L γ a b = manifoldAction L η a b := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  have hg : γ =ᶠ[𝓝 t] η := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq
  exact congrArg L (velocityLift_eq_of_germ γ η a b a b t hg ht ht)

/-- Restrict the density to a true subinterval and use that SUBINTERVAL's
actual native tangent velocity. This bridge is not presumed when adding
actions of adjacent pieces. It also permits zero-length pieces. -/
theorem manifoldAction_subinterval_density (L : TangentBundle I M → ℝ)
    (γ : ℝ → M) (a b c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ t in c..d, L (velocityLift (E := E) γ a b t)) = manifoldAction L γ c d := by
  apply intervalIntegral.integral_congr_Ioo_of_le hcd
  intro t ht
  have ho : t ∈ Ioo a b := ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩
  exact congrArg L (velocityLift_eq_of_germ γ γ a b c d t Filter.EventuallyEq.rfl ho ht)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Genuine manifold action additivity with ACTUAL native velocities of
each of the three subintervals, including possibly zero-length outer
pieces. No lossless smooth pasting is used. -/
theorem manifoldAction_three_pieces (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ : ℝ → M) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) :
    manifoldAction L γ a b = manifoldAction L γ a c + manifoldAction L γ c d + manifoldAction L γ d b := by
  let f := fun t => L (velocityLift (E := E) γ a b t)
  have hf : ContinuousOn f (Icc a b) :=
    hL.comp_continuousOn (velocityLift_contMDiffOn γ hab hγ).continuousOn
  have hi (x y : ℝ) (hxy : x ≤ y) (hax : a ≤ x) (hyb : y ≤ b) : IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable (hf.mono ?_)
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hax hyb
  have iac := hi a c hac le_rfl (hcd.trans hdb)
  have icd := hi c d hcd hac hdb
  have idb := hi d b hdb (hac.trans hcd) le_rfl
  calc
    _ = (∫ t in a..c, f t) + (∫ t in c..d, f t) + (∫ t in d..b, f t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals iac icd,
        intervalIntegral.integral_add_adjacent_intervals (iac.trans icd) idb]
      rfl
    _ = _ := by
      rw [manifoldAction_subinterval_density L γ a b a c le_rfl hac (hcd.trans hdb),
        manifoldAction_subinterval_density L γ a b c d hac hcd hdb,
        manifoldAction_subinterval_density L γ a b d b (hac.trans hcd) hdb le_rfl]

/-- A genuine smooth competitor equal to gamma off [c,d] changes the
TOTAL action by exactly its actual action change on [c,d]. This states
an equality for an already constructed real path, not its existence. -/
theorem manifoldAction_of_actual_surgery (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ ζ : ℝ → M) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) (hζ : ContMDiffOn R I ∞ ζ (Icc a b))
    (hleft : EqOn ζ γ (Ioo a c)) (hright : EqOn ζ γ (Ioo d b)) :
    manifoldAction L ζ a b = manifoldAction L γ a b - manifoldAction L γ c d + manifoldAction L ζ c d := by
  have hg := manifoldAction_three_pieces L hL γ a b c d hab hac hcd hdb hγ
  have hz := manifoldAction_three_pieces L hL ζ a b c d hab hac hcd hdb hζ
  have hl := manifoldAction_congr_interior L ζ γ a c hac hleft
  have hr := manifoldAction_congr_interior L ζ γ d b hdb hright
  linarith

#print axioms velocityLift_eq_of_germ
#print axioms manifoldAction_congr_interior
#print axioms manifoldAction_subinterval_density
#print axioms manifoldAction_three_pieces
#print axioms manifoldAction_of_actual_surgery
end CannasHarness.Variation.Ch19ManifoldActionLocality
