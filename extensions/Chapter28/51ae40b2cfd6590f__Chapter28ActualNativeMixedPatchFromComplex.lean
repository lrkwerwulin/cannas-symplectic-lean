import CannasHarness.Chapter28ActualNativePatchWindow
import CannasHarness.Chapter28ActualBookFiniteMixedPolar
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype I] [Fintype J]
local notation "C₀" => ((I⊕J)→ℂ)
local notation "S₀" => StockMixedCell I J
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᶜ" => 𝓘(ℝ,C₀)
local notation "Iˢ" => (𝓘(ℝ,CircleProductModel J).prod 𝓘(ℝ,((J→ℝ)×(I→ℂ))))
local instance stockJAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J
local notation "OC" => bookMixedPolarComplexDomain (I:=I) (J:=J)
variable {U : Opens M} {V : Opens ((I ⊕ J) → ℂ)}
variable (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,((I ⊕ J) → ℂ)) U V ∞) (b : J→ℝ)
local notation "ep" => (bookMixedPolarDiffeomorph (I:=I) b)

def actualComplexPatchMixedDomain (q : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,((I ⊕ J) → ℂ)) U V ∞) : Opens M :=
  actualPatchWindow (E:=E) (F:=C₀) (H:=E) (K:=C₀) (M:=M) (N:=C₀)
    (U:=U) (V:=V) (IM:=Iᴹ) (INM:=Iᶜ) q OC

def actualComplexPatchMixedModel (V : Opens C₀) : Opens S₀ :=
  actualPatchWindow (IM:=Iˢ) (INM:=Iᶜ) ep V

local notation "O" => actualComplexPatchMixedDomain (I:=I) (J:=J) e
local notation "W" => actualComplexPatchMixedModel (I:=I) (J:=J) b V

/-- Actual conversion of an existing native complex window to its
actual mixed chart, on both original ambient-open subtypes. -/
def actualMixedPatchToComplexManifold : Diffeomorph Iˢ Iᴹ
    (actualComplexPatchMixedModel (I:=I) (J:=J) b V)
    (actualComplexPatchMixedDomain (I:=I) (J:=J) e) ∞ :=
  (actualPatchWindowDiffeomorph (IM:=Iˢ) (INM:=Iᶜ) ep V).trans
    ((actualInfWindowComm (INM:=Iᶜ) OC V).trans (actualPatchWindowDiffeomorph (IM:=Iᴹ) (INM:=Iᶜ) e OC).symm)

theorem actualMixedPatch_complex_readout (x : W) :
    (e (Opens.inclusion (actualPatchWindow_le (IM:=Iᴹ) (INM:=Iᶜ) e OC) (actualMixedPatchToComplexManifold e b x)):C₀)=
      actualBookMixedPolarWrite b x.val := by
  let y := actualInfWindowComm (INM:=Iᶜ) OC V (actualPatchWindowDiffeomorph (IM:=Iˢ) (INM:=Iᶜ) ep V x)
  have h := (actualPatchWindowDiffeomorph (IM:=Iᴹ) (INM:=Iᶜ) e OC).apply_symm_apply y
  change (actualPatchWindowDiffeomorph (IM:=Iᴹ) (INM:=Iᶜ) e OC (actualMixedPatchToComplexManifold e b x))=y at h
  exact congrArg (Subtype.val : (V⊓OC : Opens C₀)→C₀) h

/-- The actual free moment formula on the original target, for a
genuine complex chart with the book quadratic moment equations. -/
theorem actualMixedPatch_free_moment
    (ν : M→(I⊕J)→ℝ)
    (hν : ∀(x : U) (j : J),ν x.val (Sum.inr j)=
      b j-Complex.normSq ((e x).val (Sum.inr j))/2)
    (x : W) (j : J) :
    ν (actualMixedPatchToComplexManifold e b x).val (Sum.inr j)=x.val.2.1 j := by
  let z : U := Opens.inclusion (actualPatchWindow_le (IM:=Iᴹ) (INM:=Iᶜ) e OC) (actualMixedPatchToComplexManifold e b x)
  let y : bookMixedPolarFreeDomain (I:=I) b := Opens.inclusion (actualPatchWindow_le (IM:=Iˢ) (INM:=Iᶜ) ep V) x
  have hy : (b j)-Complex.normSq (actualBookMixedPolarWrite b x.val (Sum.inr j))/2=x.val.2.1 j := by
    have h := congrArg (fun a : bookPolarStrictFreeDomain (b j)↦a.val.2)
      (bookPolarFreeRead_write (b j) (bookMixedPolarFreeCoordinate b y j))
    exact h
  have h := hν z j
  have hr := congrFun (actualMixedPatch_complex_readout e b x) (Sum.inr j)
  rwa [hr,hy] at h

/-- The exact original active moment equations, including every
zero coordinate, expressed in the same mixed chart. -/
theorem actualMixedPatch_active_moment
    (ν : M→(I⊕J)→ℝ) (d : I→ℝ)
    (hν : ∀(x : U) (i : I),ν x.val (Sum.inl i)=
      d i-Complex.normSq ((e x).val (Sum.inl i))/2)
    (x : W) (i : I) :
    ν (actualMixedPatchToComplexManifold e b x).val (Sum.inl i)=
      d i - Complex.normSq (x.val.2.2 i)/2 := by
  let z : U := Opens.inclusion (actualPatchWindow_le (IM:=Iᴹ) (INM:=Iᶜ) e OC) (actualMixedPatchToComplexManifold e b x)
  have h := hν z i
  have hr := congrFun (actualMixedPatch_complex_readout e b x) (Sum.inl i)
  rwa [hr] at h

end CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
