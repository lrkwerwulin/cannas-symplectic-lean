import CannasHarness.Chapter28ActualCouplingTwoFormSymmetry

/-! Actual LEFT original-G invariance on the genuine original group
product. This is distinct from balanced stabilizer H basicness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeProductLeftInvariance
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
variable {D S G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×S) := nativeProductChartedSpace (D := D) (G := G) (S := S)

/-- Literal LEFT original group map on the whole true product. -/
def nativeProductLeftMap (a : G) (z : G×S) : G×S := (a*z.1,z.2)

/-- Genuine smoothness, not a substituted additive action. -/
theorem nativeProductLeftMap_smooth (a : G) : ContMDiff IX IX ∞ (nativeProductLeftMap (S := S) a) := by
  have hG : ContMDiff ID ID ∞ (fun g : G ↦ a*g) := contMDiff_const.mul contMDiff_id
  have h : ContMDiff ((ID).prod IS) ((ID).prod IS) ∞ (nativeProductLeftMap (S := S) a) :=
    hG.prodMap contMDiff_id
  convert! h using 1 <;> exact modelWithCornersSelf_prod

/-- Full actual native differential of original left translation. -/
theorem nativeProductLeftMap_native_jet (a : G) (z : G×S) :
    (mfderiv IX IX (nativeProductLeftMap (S := S) a) z : X →L[ℝ] X) =
      (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap (ContinuousLinearMap.id ℝ S) := by
  have hg : MDifferentiableAt ID ID (fun g : G ↦ a*g) z.1 :=
    (show ContMDiff ID ID ∞ (fun g : G ↦ a*g) from contMDiff_const.mul contMDiff_id).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IS IS (id : S → S) z.2 := mdifferentiableAt_id
  have h := mfderiv_prodMap hg hs
  have hi : (mfderiv IS IS (id : S → S) z.2 : S →L[ℝ] S) = ContinuousLinearMap.id ℝ S := mfderiv_id
  change (mfderiv IX IX (nativeProductLeftMap (S := S) a) z : X →L[ℝ] X) =
    (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap (mfderiv IS IS (id : S → S) z.2) at h
  exact h.trans (congrArg (fun A : S →L[ℝ] S ↦ (mfderiv ID ID (fun g : G ↦ a*g) z.1).prodMap A) hi)

/-- True left-G coframe cancellation in the original abelian group;
no assumption that a lies in the stabilizer. -/
theorem nativeLeftCoframe_left_translation [IsMulCommutative G] (a g : G) (u : D) :
    nativeLeftCoframe (D := D) (a*g) (mfderiv ID ID (fun h : G ↦ a*h) g u) = nativeLeftCoframe (D := D) g u := by
  have hf : (fun h : G ↦ a*h) = (fun h : G ↦ h*a) := funext (mul_comm' a)
  have hd := congrArg (fun f : G → G ↦ mfderiv ID ID f g u) hf
  have hc := congrArg (fun A : D →L[ℝ] D ↦ A u) (nativeLeftCoframe_right_translation (D := D) g a)
  exact (congrArg₂ (fun (k : G) (v : D) ↦ nativeLeftCoframe (D := D) k v) (mul_comm' a g) hd).trans hc

/-- Actual left-G invariance for ANY genuine smooth-coefficient product
potential, proved from the original coframe and full native derivative. -/
theorem nativeProductLeftPotential_left_invariant [IsMulCommutative G]
    (m : S → D →L[ℝ] ℝ) (a : G) :
    Form.pullback (E := X) (F := X) (nativeProductLeftMap (S := S) a) (nativeProductLeftPotential m) =
      nativeProductLeftPotential m := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  have hD := congrArg (fun A : X →L[ℝ] X ↦ (A (vs 0)).1) (nativeProductLeftMap_native_jet a z)
  change (mfderiv IX IX (nativeProductLeftMap (S := S) a) z (vs 0)).1 =
    mfderiv ID ID (fun g : G ↦ a*g) z.1 (vs 0).1 at hD
  change m z.2 (nativeLeftCoframe (D := D) (a*z.1)
    ((mfderiv IX IX (nativeProductLeftMap (S := S) a) z (vs 0)).1)) =
      m z.2 (nativeLeftCoframe (D := D) z.1 (vs 0).1)
  exact congrArg (m z.2) ((congrArg (nativeLeftCoframe (D := D) (a*z.1)) hD).trans
    (nativeLeftCoframe_left_translation a z.1 (vs 0).1))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The actual parameter Liouville one-form is invariant under all
original left-G maps, without symplectic preservation assumptions. -/
theorem nativeParameterLiouville_left_invariant (B : E →L[ℝ] E →L[ℝ] ℝ) (R : S →L[ℝ] E) (a : G) :
    Form.pullback (E := X) (F := X) (nativeProductLeftMap (S := S) a)
      (nativeParameterLiouville (D := D) (G := G) B R) = nativeParameterLiouville (D := D) (G := G) B R := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  have hD := congrArg (fun A : X →L[ℝ] X ↦ (A (vs 0)).2) (nativeProductLeftMap_native_jet a z)
  change (mfderiv IX IX (nativeProductLeftMap (S := S) a) z (vs 0)).2 = (vs 0).2 at hD
  change (1/2 : ℝ)*B (R z.2) (R ((mfderiv IX IX (nativeProductLeftMap (S := S) a) z (vs 0)).2)) =
    (1/2 : ℝ)*B (R z.2) (R (vs 0).2)
  exact congrArg (fun w : S ↦ (1/2 : ℝ)*B (R z.2) (R w)) hD

end CannasHarness.Chapter28NativeProductLeftInvariance
