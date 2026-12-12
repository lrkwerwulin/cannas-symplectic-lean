import CannasHarness.Chapter28NativeProductLeftInvariance
import CannasHarness.Chapter28OpenProductInclusion

/-! Actual original left-G maps on true open parameter domains, with
exact derivative compatibility and literal restricted-form invariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeOpenProductLeftMap
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeProductLeftInvariance
open CannasHarness.Chapter28OpenProductInclusion
variable {D S G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×S) := nativeProductChartedSpace (D := D) (G := G) (S := S)
local instance smallCharts (U : TopologicalSpace.Opens S) : ChartedSpace X (G×U) :=
  inferInstanceAs (ChartedSpace (ModelProd D S) (G×U))

/-- True left action on the actual open product source. -/
def nativeOpenProductLeftMap (U : TopologicalSpace.Opens S) (a : G) (z : G×U) : G×U := (a*z.1,z.2)

theorem nativeOpenProductLeftMap_smooth (U : TopologicalSpace.Opens S) (a : G) :
    ContMDiff IX IX ∞ (nativeOpenProductLeftMap U a) := by
  have hG : ContMDiff ID ID ∞ (fun g : G ↦ a*g) := contMDiff_const.mul contMDiff_id
  have h : ContMDiff ((ID).prod IS) ((ID).prod IS) ∞ (nativeOpenProductLeftMap U a) := hG.prodMap contMDiff_id
  convert! h using 1 <;> exact modelWithCornersSelf_prod

/-- Full native derivative on the true open source, not a source-jet premise. -/
theorem nativeOpenProductLeftMap_native_jet (U : TopologicalSpace.Opens S) (a : G) (z : G×U) :
    (mfderiv IX IX (nativeOpenProductLeftMap U a) z : X →L[ℝ] X) =
      (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap (ContinuousLinearMap.id ℝ S) := by
  have hg : MDifferentiableAt ID ID (fun g : G ↦ a*g) z.1 :=
    (show ContMDiff ID ID ∞ (fun g : G ↦ a*g) from contMDiff_const.mul contMDiff_id).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IS IS (id : U → U) z.2 := mdifferentiableAt_id
  have h := mfderiv_prodMap hg hs
  have hi : (mfderiv IS IS (id : U → U) z.2 : S →L[ℝ] S) = ContinuousLinearMap.id ℝ S := mfderiv_id
  change (mfderiv IX IX (nativeOpenProductLeftMap U a) z : X →L[ℝ] X) =
    (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap (mfderiv IS IS (id : U → U) z.2) at h
  exact h.trans (congrArg (fun A : S →L[ℝ] S ↦ (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap A) hi)

/-- Actual open and ambient jets coincide under the unchanged tangent model. -/
theorem nativeOpenProductLeftMap_ambient_jet (U : TopologicalSpace.Opens S) (a : G) (z : G×U) :
    (mfderiv IX IX (nativeOpenProductLeftMap U a) z : X →L[ℝ] X) =
      (mfderiv IX IX (nativeProductLeftMap (S := S) a) (openProductInclusion U z) : X →L[ℝ] X) :=
  (nativeOpenProductLeftMap_native_jet U a z).trans (nativeProductLeftMap_native_jet a (openProductInclusion U z)).symm

/-- Genuine ambient left invariance yields actual restricted native
invariance on the true open source, in arbitrary form degree. -/
theorem nativeOpenProductLeftMap_restricted_invariance {k : ℕ}
    (U : TopologicalSpace.Opens S) (a : G) (A : Form X (G×S) k)
    (hA : Form.pullback (E := X) (F := X) (nativeProductLeftMap (S := S) a) A = A) :
    Form.pullback (E := X) (F := X) (nativeOpenProductLeftMap U a)
      (fun z : G×U ↦ A (openProductInclusion U z)) = (fun z : G×U ↦ A (openProductInclusion U z)) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  have hInv := congrArg (fun B : X [⋀^Fin k]→L[ℝ] ℝ ↦ B vs) (congrFun hA (openProductInclusion U z))
  have hD := nativeOpenProductLeftMap_ambient_jet (D := D) U a z
  have ht : (mfderiv IX IX (nativeOpenProductLeftMap U a) z : X →L[ℝ] X) ∘ vs =
      (mfderiv IX IX (nativeProductLeftMap (S := S) a) (openProductInclusion U z) : X →L[ℝ] X) ∘ vs := by
    funext i
    exact congrArg (fun L : X →L[ℝ] X ↦ L (vs i)) hD
  change A (nativeProductLeftMap (S := S) a (openProductInclusion U z))
    ((mfderiv IX IX (nativeOpenProductLeftMap U a) z : X →L[ℝ] X) ∘ vs) = A (openProductInclusion U z) vs
  exact (congrArg (A (nativeProductLeftMap (S := S) a (openProductInclusion U z))) ht).trans hInv

end CannasHarness.Chapter28NativeOpenProductLeftMap
