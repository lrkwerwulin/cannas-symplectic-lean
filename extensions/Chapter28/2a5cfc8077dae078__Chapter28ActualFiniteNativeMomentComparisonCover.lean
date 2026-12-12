import CannasHarness.Chapter28NativeSaturatedMomentComparison
import CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
variable {E F M N V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup V] [Group G] [MulAction G M] [MulAction G N]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
variable (μ : M→V) (ν : N→V) (Ω : Form E M 2) (Ψ : Form F N 2)
variable (hμ : Continuous μ) (hν : Continuous ν)
variable (S : Set V)

/-- Actual compact-base gluing input, including the chosen finite
cover and the original smooth symplectic comparison on every patch. -/
structure ActualFiniteNativeMomentComparisonCover where
  Index : Type
  finiteIndex : Fintype Index
  windows : Index→Set V
  open_windows : ∀ i,IsOpen (windows i)
  covers : S⊆⋃i,windows i
  comparison : ∀ i,
    ActualNativeSaturatedComparison (G:=G) μ ν Ω Ψ hμ hν (windows i) (open_windows i)

variable (C : ActualFiniteNativeMomentComparisonCover (G:=G) μ ν Ω Ψ hμ hν S)
local notation "U" => C.windows
local notation "L" => actualNativeMomentOpen μ hμ
local notation "R" => actualNativeMomentOpen ν hν

/-- Turn exactly those restricted diffeomorphisms into the established
same-moment patch interface, without introducing an alternate topology. -/
def actualFiniteCoverComp :
    ActualMomentOpenComparisons μ ν U where
  patch := fun i↦(C.comparison i).chart.toHomeomorph
  moment := fun i↦(C.comparison i).moment

theorem actualFiniteCoverComp_forward (i : C.Index) :
    ContMDiff Iᴹ Iᴺ ∞ (fun x : L (U i) (C.open_windows i)↦(actualFiniteCoverComp μ ν Ω Ψ hμ hν S C |>.patch i x : N)) :=
  contMDiff_subtype_val.comp (C.comparison i).chart.contMDiff

theorem actualFiniteCoverComp_backward (i : C.Index) :
    ContMDiff Iᴺ Iᴹ ∞ (fun x : R (U i) (C.open_windows i)↦((actualFiniteCoverComp μ ν Ω Ψ hμ hν S C |>.patch i).symm x : M)) :=
  contMDiff_subtype_val.comp (C.comparison i).chart.symm.contMDiff

theorem actualFiniteCoverComp_form (i : C.Index) :
    Form.pullback (E:=E) (F:=F)
      (fun x : L (U i) (C.open_windows i)↦(actualFiniteCoverComp μ ν Ω Ψ hμ hν S C |>.patch i x:N)) Ψ =
      Form.pullback (E:=E) (F:=E) (Subtype.val : L (U i) (C.open_windows i)→M) Ω :=
  (C.comparison i).form

theorem actualFiniteCoverComp_equivariance (i : C.Index) (a : G) (x : M)
    (hx : μ x∈U i) (hax : μ (a•x)∈U i) :
    (actualFiniteCoverComp μ ν Ω Ψ hμ hν S C |>.patch i ⟨a•x,hax⟩ : N) =
      a•(actualFiniteCoverComp μ ν Ω Ψ hμ hν S C |>.patch i ⟨x,hx⟩:N) :=
  (C.comparison i).equivariant a x hx hax

omit C in
/-- Choose a genuine finite subcover of the compact moment image
from actual comparisons around its points. The U-index type is
the subtype of this concrete finite subcover, not a supplied cover. -/
theorem exists_actualFiniteNativeMomentComparisonCover (hS : IsCompact S)
    (hLocal : ∀ q∈S,∃ (W : Set V)(hW : IsOpen W),q∈W ∧
      Nonempty (ActualNativeSaturatedComparison (G:=G) μ ν Ω Ψ hμ hν W hW)) :
    Nonempty (ActualFiniteNativeMomentComparisonCover (G:=G) μ ν Ω Ψ hμ hν S) := by
  classical
  let W (q : S) : Set V := (hLocal q.val q.property).choose
  have hW (q : S) : IsOpen (W q) := (hLocal q.val q.property).choose_spec.choose
  have hData (q : S) : q.val∈W q ∧
      Nonempty (ActualNativeSaturatedComparison (G:=G) μ ν Ω Ψ hμ hν (W q) (hW q)) :=
    (hLocal q.val q.property).choose_spec.choose_spec
  have hCover : S⊆⋃q : S,W q := fun q hq↦mem_iUnion.mpr ⟨⟨q,hq⟩,(hData ⟨q,hq⟩).1⟩
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover W hW hCover
  refine ⟨⟨↥s,inferInstance,fun i↦W i.val,fun i↦hW i.val,?_,fun i↦(hData i.val).2.some⟩⟩
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hq)
  obtain ⟨hiS,hqi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hiS⟩,hqi⟩

variable [TopologicalSpace G] [CompactSpace G] [CompactSpace M] [CompactSpace N]
  [T2Space M] [T2Space N]
  [ContinuousSMul G M] [ContinuousSMul G N]

omit C in
/-- The only local inputs are genuine orbitwise equivariant
symplectic charts and local fiber identities. Connected original
fibers and compactness give the cover, exact inverse charts,
pullbacks and marked transition domains without extra witnesses. -/
theorem exists_actualFiniteNativeMomentComparisonCover_of_orbitGerms
    (hS : IsCompact S)
    (hLocal : ∀ q∈S,Nonempty (ActualLocalMomentOrbitGerm (G:=G) μ ν Ω Ψ q))
    (hConnM : ∀ q∈S,IsPreconnected (μ ⁻¹' ({q}:Set V)))
    (hConnN : ∀ q∈S,IsPreconnected (ν ⁻¹' ({q}:Set V)))
    (hInvM : ∀ (a : G) (x : M),μ (a•x)=μ x)
    (hInvN : ∀ (a : G) (y : N),ν (a•y)=ν y) :
    Nonempty (ActualFiniteNativeMomentComparisonCover (G:=G) μ ν Ω Ψ hμ hν S) :=
  exists_actualFiniteNativeMomentComparisonCover μ ν Ω Ψ hμ hν S hS
    (fun q hq↦exists_actualSaturatedComparison_of_orbitGerm μ ν Ω Ψ hμ hν q
      (hLocal q hq).some (hConnM q hq) (hConnN q hq) hInvM hInvN)

end CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
