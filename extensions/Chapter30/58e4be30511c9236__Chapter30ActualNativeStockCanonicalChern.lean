import CannasHarness.Chapter30ActualNativeStockPhaseCover
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn

/-! Canonical actual integral circle class on a compact
Hausdorff smooth base. The lifted refinement is constructed
from honest section/fibre coordinates rather than supplied,
and different native atlases give the same integral class. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

structure BookNativeStockCircleAtlas (π : P→B) (act : SmoothAction StockCircleModel Circle F P) where
  projectionSmooth : ContMDiff IP IB ∞ π
  free : ∀ p g h,act.action g p=act.action h p → g=h
  cover : BookNativeCechOpenCover B
  sec : cover.Index→B→P
  secProject : ∀ i x,x∈cover.opens i → π (sec i x)=x
  secSmooth : ∀ i,ContMDiffOn IB IP ∞ (sec i) (cover.opens i)
  coord : cover.Index→P→Circle
  coordSmooth : ∀ i,ContMDiffOn IP IC ∞ (coord i) (π ⁻¹' cover.opens i)
  coordRecovers : ∀ i p,π p∈cover.opens i → act.action (coord i p) (sec i (π p))=p

variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=E) π act

theorem BookNativeStockCircleAtlas.coordinate_is_gauge (A : Atlas)
    (i j : A.cover.Index) (x : B) (hi : x∈A.cover.opens i) (hj : x∈A.cover.opens j) :
    act.action (A.coord i (A.sec j x)) (A.sec i x)=A.sec j x := by
  have he := A.coordRecovers i (A.sec j x) (by rw [A.secProject j x hj]; exact hi)
  rw [A.secProject j x hj] at he
  exact he

def BookNativeStockCircleAtlas.phases (A : Atlas) : BookNativeCechCirclePhases (E:=E) A.cover where
  phase := fun i j x => A.coord i (A.sec j x)
  smooth i j := by
    apply (A.coordSmooth i).comp ((A.secSmooth j).mono inter_subset_right)
    intro x hx
    change π (A.sec j x)∈A.cover.opens i
    rw [A.secProject j x hx.2]
    exact hx.1
  cocycle i j k x hi hj hk := by
    apply A.free (A.sec i x)
    rw [act.mul,A.coordinate_is_gauge i j x hi hj,A.coordinate_is_gauge j k x hj hk,
      A.coordinate_is_gauge i k x hi hk]

structure BookNativeStockLiftedAtlas (A : Atlas) where
  cover : BookNativeCechOpenCover B
  label : cover.Index→A.cover.Index
  subordinate : ∀ i,cover.opens i⊆A.cover.opens (label i)
  lift : BookCechSmoothCircleLifts (E:=E) cover.opens
  phase_eq : ∀ i j,lift.phase i j=A.phases.phase (label i) (label j)

def BookNativeStockLiftedAtlas.sections {A : Atlas} (L : BookNativeStockLiftedAtlas A) :
    L.cover.Index→B→P :=
  fun i => A.sec (L.label i)

theorem BookNativeStockLiftedAtlas.sections_project {A : Atlas} (L : BookNativeStockLiftedAtlas A)
    (i : L.cover.Index) (x : B) (hx : x∈L.cover.opens i) :
    π (L.sections i x)=x :=
  A.secProject (L.label i) x (L.subordinate i hx)

theorem BookNativeStockLiftedAtlas.sections_smooth {A : Atlas} (L : BookNativeStockLiftedAtlas A)
    (i : L.cover.Index) : ContMDiffOn IB IP ∞ (L.sections i) (L.cover.opens i) :=
  (A.secSmooth (L.label i)).mono (L.subordinate i)

theorem BookNativeStockLiftedAtlas.sections_gauge {A : Atlas} (L : BookNativeStockLiftedAtlas A)
    (i j : L.cover.Index) (x : B) (hi : x∈L.cover.opens i) (hj : x∈L.cover.opens j) :
    L.sections j x=act.action (L.lift.phase i j x) (L.sections i x) := by
  rw [L.phase_eq i j]
  exact (A.coordinate_is_gauge (L.label i) (L.label j) x (L.subordinate i hi) (L.subordinate j hj)).symm

theorem book_native_stock_lifted_atlas_class_eq
    {A A' : Atlas} (L : BookNativeStockLiftedAtlas A) (M : BookNativeStockLiftedAtlas A') :
    bookNativeStockChernCoveredClass L.cover L.lift=bookNativeStockChernCoveredClass M.cover M.lift :=
  book_native_stock_covered_chern_independent_of_sections π act A.free L.cover M.cover L.lift M.lift
    L.sections M.sections M.sections_project (fun i => (M.sections_smooth i).continuousOn)
    L.sections_gauge M.sections_gauge (fun i => A.coord (L.label i))
    (fun i => (A.coordSmooth (L.label i)).continuousOn.mono
      (fun _ hx => L.subordinate i hx))
    (fun i p h => A.coordRecovers (L.label i) p (L.subordinate i h))

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

theorem BookNativeStockCircleAtlas.exists_lifted (A : Atlas) :
    Nonempty (BookNativeStockLiftedAtlas A) := by
  letI : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact E B
  letI : PseudoMetricSpace B := TopologicalSpace.pseudoMetrizableSpacePseudoMetric B
  obtain ⟨V,r,hr,L,hPhase⟩ := book_native_stock_phase_cover_exists_lifts A.cover A.phases
  exact ⟨⟨V,r,hr,L,hPhase⟩⟩

/-- Canonical integral class of the actual circle atlas;
independent of its lifts, section choices, and atlas. -/
def BookNativeStockCircleAtlas.chern (A : Atlas) : BookNativeIntegralCechH2 B :=
  let L := Classical.choice A.exists_lifted
  bookNativeStockChernCoveredClass L.cover L.lift

theorem BookNativeStockCircleAtlas.chern_eq (A A' : Atlas) : A.chern=A'.chern :=
  book_native_stock_lifted_atlas_class_eq (Classical.choice A.exists_lifted) (Classical.choice A'.exists_lifted)

variable [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Exact compact native circle Chern–curvature comparison.
A true lifted cover and all smooth and closed representative
proofs are constructed; only the underlying principal atlas
and actual basic pullback of the given normalized connection
remain input. The legacy formal quotient is not referenced. -/
theorem book_native_stock_canonical_chern_eq_negative_curvature
    (A : Atlas) (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1)
    (β : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    ∃ (hβs : β.IsSmooth) (hβc : β.IsClosed),
      bookNativeIntegralCechComparison (E:=E) A.chern=bookNativeNegativeCurvatureClass β hβs hβc := by
  let L := Classical.choice A.exists_lifted
  exact book_native_stock_covered_chern_comparison L.cover L.lift π A.projectionSmooth act
    L.sections L.sections_smooth L.sections_project L.sections_gauge α hα hInv hNorm β hβ

#print axioms BookNativeStockCircleAtlas.phases
#print axioms book_native_stock_lifted_atlas_class_eq
#print axioms BookNativeStockCircleAtlas.exists_lifted
#print axioms BookNativeStockCircleAtlas.chern_eq
#print axioms book_native_stock_canonical_chern_eq_negative_curvature
end CannasHarness.Smooth.Ch30NativeChern
