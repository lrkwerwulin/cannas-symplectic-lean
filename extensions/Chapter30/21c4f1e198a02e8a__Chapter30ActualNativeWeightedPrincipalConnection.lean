import CannasHarness.Chapter30ActualNativePrincipalPhaseConnections
import CannasHarness.Chapter30ActualNativeStockBasicCurvature
import CannasHarness.Chapter30ActualCechSmoothWeights

/-! A true principal connection, constructed rather than supplied:
pull the finite subordinate weights back along the actual
projection, support-extend the genuine local phase forms,
and sum. Its basic curvature descends to the very same base. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {F E P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=E) π act
variable (A : BookNativeStockCircleAtlas (E:=E) π act)
include A
local notation "Weights" => BookNativeCechSmoothWeights (E:=E) A.cover.opens
local notation "W" => (fun i : A.cover.Index=>π⁻¹' A.cover.opens i)

def bookNativeWeightedPrincipalConnection (w : Weights) : Form F P 1 :=
  ∑ i∈w.keys,(fun p=>w.weight i (π p) • A.phaseDifferential i p)

theorem book_native_weighted_principal_connection_eval (w : Weights) (p : P) (v : F) :
    Form.eval₁ (bookNativeWeightedPrincipalConnection A w) p v=
      ∑ i∈w.keys,w.weight i (π p)*Form.eval₁ (A.phaseDifferential i) p v := by
  change (∑ i∈w.keys,(fun p=>w.weight i (π p) • A.phaseDifferential i p) : Form F P 1) p ![v]=_
  simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rfl

variable [IsManifold 𝓘(ℝ,F) ∞ P]
variable (hπ : ∀ g p,π (act.action g p)=π p)

include hπ in
theorem book_native_weighted_principal_connection_invariant (w : Weights)
    (g : Circle) (p : P) (v : F) :
    Form.eval₁ (bookNativeWeightedPrincipalConnection A w) (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=
      Form.eval₁ (bookNativeWeightedPrincipalConnection A w) p v := by
  rw [book_native_weighted_principal_connection_eval,book_native_weighted_principal_connection_eval]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hπ]
  by_cases hp : π p∈A.cover.opens i
  · rw [A.phaseDifferential_action hπ i g p hp]
  · have hz : w.weight i (π p)=0 := by
      by_contra h
      exact hp (w.inside i hi (π p) h)
    simp only [hz,zero_mul]

include hπ in
theorem book_native_weighted_principal_connection_period_one (w : Weights) (p : P) :
    Form.eval₁ (bookNativeWeightedPrincipalConnection A w) p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ=>act.action (actualBookCircleExp t) p) 0) 1)=1 := by
  rw [book_native_weighted_principal_connection_eval]
  calc
    _ = ∑ i∈w.keys,w.weight i (π p) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : π p∈A.cover.opens i
      · rw [A.phaseDifferential_period_one hπ i p hp,mul_one]
      · have hz : w.weight i (π p)=0 := by
          by_contra h
          exact hp (w.inside i hi (π p) h)
        simp only [hz,zero_mul]
    _ = 1 := w.sum_one (π p)

omit [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem book_native_weighted_principal_connection_weight_tsupport (w : Weights) (i : A.cover.Index) :
    tsupport (w.weight i ∘ π)⊆W i := by
  intro p hp
  by_contra hW
  have hz : w.weight i =ᶠ[𝓝 (π p)] (0:B→ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp fun hp' => hW (w.topSupport i hp')
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
  exact hz.comp_tendsto (A.projectionSmooth.continuous.continuousAt (x:=p)).tendsto

variable [FiniteDimensional ℝ F] [T2Space P] [CompactSpace P]

theorem book_native_weighted_principal_connection_smooth (w : Weights) :
    (bookNativeWeightedPrincipalConnection A w).IsSmooth := by
  apply (book_native_cech_smoothOn_univ _).mp
  apply book_native_cech_form_sum_smoothOn
  intro i _
  apply book_native_cech_patch_weight_smoothOn univ (W i) isOpen_univ (A.phaseDomain_open i)
    (w.weight i ∘ π) ((w.smooth i).comp A.projectionSmooth)
    (book_native_weighted_principal_connection_weight_tsupport A w i)
  rw [univ_inter]
  exact book_native_period_one_phase_differential_smoothOn (W i) (A.phaseDomain_open i)
    (A.coord i) (A.coordSmooth i)

omit [FiniteDimensional ℝ F] [T2Space P] [CompactSpace P] in
structure BookNativeStockWeightedReferenceCurvature where
  weights : Weights
  alpha_smooth : (bookNativeWeightedPrincipalConnection A weights).IsSmooth
  alpha_invariant : ∀ (g : Circle) (p : P) (v : F),
    Form.eval₁ (bookNativeWeightedPrincipalConnection A weights) (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=
      Form.eval₁ (bookNativeWeightedPrincipalConnection A weights) p v
  alpha_period_one : ∀ p : P,Form.eval₁ (bookNativeWeightedPrincipalConnection A weights) p
    ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ=>act.action (actualBookCircleExp t) p) 0) 1)=1
  beta : Form E B 2
  beta_smooth : beta.IsSmooth
  beta_closed : beta.IsClosed
  derivative_eq_pullback : Form.exteriorDerivative (bookNativeWeightedPrincipalConnection A weights)=
    Form.pullback π beta
  canonical_chern_eq_negative :
    ∀ [IsManifold 𝓘(ℝ,E) ∞ B] [FiniteDimensional ℝ E]
      [T2Space B] [CompactSpace B],
      bookNativeIntegralCechComparison (E:=E) A.chern=
        bookNativeNegativeCurvatureClass beta beta_smooth beta_closed

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]

omit [CompactSpace P] in
include hπ in
theorem exists_book_native_stock_weighted_reference_curvature :
    Nonempty (BookNativeStockWeightedReferenceCurvature A) := by
  letI : CompactSpace P := isCompact_univ_iff.mp (book_native_stock_circle_total_isCompact A)
  obtain ⟨w⟩ := exists_book_native_cech_smooth_weights (E:=E) A.cover.opens
    A.cover.open_opens A.cover.covers
  let α := bookNativeWeightedPrincipalConnection A w
  have hs : α.IsSmooth := book_native_weighted_principal_connection_smooth A w
  have hI := book_native_weighted_principal_connection_invariant A hπ w
  have hN := book_native_weighted_principal_connection_period_one A hπ w
  obtain ⟨β,hβs,hβc,hβ,hC⟩ := book_native_stock_connection_constructs_basic_curvature A α hs hI hN
  exact ⟨⟨w,hs,hI,hN,β,hβs,hβc,hβ,hC⟩⟩

#print axioms book_native_weighted_principal_connection_eval
#print axioms book_native_weighted_principal_connection_invariant
#print axioms book_native_weighted_principal_connection_period_one
#print axioms book_native_weighted_principal_connection_weight_tsupport
#print axioms book_native_weighted_principal_connection_smooth
#print axioms exists_book_native_stock_weighted_reference_curvature
end CannasHarness.Smooth.Ch30NativeChern
