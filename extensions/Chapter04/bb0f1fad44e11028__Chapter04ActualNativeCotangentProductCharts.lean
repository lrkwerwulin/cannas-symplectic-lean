import CannasHarness.Chapter04ActualCotangentProductLinearCoordinates
import CannasHarness.Chapter20NativeCotangentExtChartOverlap
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The true stock Hom-bundle carrier of T*(X₁×X₂) splits into the
product of the two same stock cotangent total spaces. The statement is
about the original chart on each actual total space and the actual
inverse-chart differentials of the two bases. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The literal stock product atlas on the explicit Cartesian model
for the same native product, not a second atlas on its base. -/
scoped instance (priority := 10) actualRealCotProductChartedSpace :
    ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E×F)
local notation "CA" => NativeCot (E := E) (M := M)
local notation "CB" => NativeCot (E := F) (M := N)
local notation "CC" => NativeCot (E := E×F) (M := M×N)
local notation "ICA" => ModelWithCorners.prod IE 𝓘(ℝ,CDual E)
local notation "ICB" => ModelWithCorners.prod IF 𝓘(ℝ,CDual F)
local notation "ICC" => ModelWithCorners.prod IB 𝓘(ℝ,CDual (E×F))
local notation "ICQ" => ModelWithCorners.prod ICA ICB

def cotProductSplit (z : CC) : CA × CB :=
  let p : CDual (E×F) := z.snd
  (⟨z.proj.1,(dualSplit p).1⟩,⟨z.proj.2,(dualSplit p).2⟩)

def cotProductJoin (z : CA × CB) : CC :=
  let p : CDual E × CDual F := (z.1.snd,z.2.snd)
  ⟨(z.1.proj,z.2.proj),dualJoin p⟩

theorem cotProduct_split_base_left (z : CC) : (cotProductSplit z).1.proj = z.proj.1 := rfl

theorem cotProduct_split_base_right (z : CC) : (cotProductSplit z).2.proj = z.proj.2 := rfl

theorem cotProduct_join_base (z : CA × CB) : (cotProductJoin z).proj = (z.1.proj,z.2.proj) := rfl

theorem cotProductJoin_split (z : CC) : cotProductJoin (cotProductSplit z) = z := by
  rcases z with ⟨⟨a,b⟩,p⟩
  exact congrArg (fun q : CDual (E×F) => (⟨(a,b),q⟩ : CC)) (dualJoin_split (E := E) (F := F) p)

theorem cotProductSplit_join (z : CA × CB) : cotProductSplit (cotProductJoin z) = z := by
  rcases z with ⟨⟨a,p⟩,⟨b,q⟩⟩
  have h := dualSplit_join (E := E) (F := F) ((p : CDual E),(q : CDual F))
  exact Prod.ext
    (congrArg (fun w : CDual E × CDual F => (⟨a,w.1⟩ : CA)) h)
    (congrArg (fun w : CDual E × CDual F => (⟨b,w.2⟩ : CB)) h)

/-- Same native cotangent carriers, before any regularity assertion. -/
def cotProductEquiv : CC ≃ (CA × CB) where
  toFun := cotProductSplit
  invFun := cotProductJoin
  left_inv := cotProductJoin_split
  right_inv := cotProductSplit_join

def cotProductMarked (a : M) (b : N) : Set (M × N) :=
  (chartAt E a).source ×ˢ (chartAt F b).source

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem cotProductMarked_source (a : M) (b : N) :
    (chartAt (E×F) (a,b)).source = cotProductMarked (E := E) (F := F) a b := rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

scoped instance nativeRealCotProductIsManifold : IsManifold 𝓘(ℝ,E×F) ∞ (M×N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F)) M N

theorem nativeCotProduct_inverse_base_jet (a : M) (b : N) (u : E) (v : F)
    (hu : u ∈ (chartAt E a).target) (hv : v ∈ (chartAt F b).target) :
    (mfderiv IB IB (chartAt (E×F) (a,b)).symm (u,v) : (E×F) →L[ℝ] (E×F)) =
      (mfderiv IE IE (chartAt E a).symm u).prodMap (mfderiv IF IF (chartAt F b).symm v) := by
  have hC : chartAt (E×F) (a,b) = (chartAt E a).prod (chartAt F b) := rfl
  rw [hC,OpenPartialHomeomorph.prod_symm,modelWithCornersSelf_prod]
  have hF : (↑((chartAt E a).symm.prod (chartAt F b).symm) : E×F → M×N) =
    Prod.map (chartAt E a).symm (chartAt F b).symm := rfl
  rw [hF]
  have hdu : MDifferentiableAt IE IE (chartAt E a).symm u :=
    (mdifferentiable_chart (I := IE) a).symm.mdifferentiableAt (x := u) hu
  have hdv : MDifferentiableAt IF IF (chartAt F b).symm v :=
    (mdifferentiable_chart (I := IF) b).symm.mdifferentiableAt (x := v) hv
  have h := mfderiv_prodMap (p := (u,v)) hdu hdv
  rw [chartedSpaceSelf_prod] at h
  exact h

theorem cotProduct_ext_source (a : M) (b : N) (z : CC)
    (hz : z.proj ∈ cotProductMarked (E := E) (F := F) a b) :
    z ∈ (cotExtChart (E := E×F) (a,b)).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart (E := E×F) (a,b)).source
  rw [cotChart_source]
  exact hz

theorem cotSingle_ext_source {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    (a : X) (z : NativeCot (E := V) (M := X)) (hz : z.proj ∈ (chartAt V a).source) :
    z ∈ (cotExtChart (E := V) a).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart (E := V) a).source
  rw [cotChart_source]
  exact hz

/-- The pair of old cotangent charts is literally the extended chart
of the native product manifold at the pair of zero covectors. -/
theorem cotProduct_target_chart (a : M) (b : N) :
    extChartAt ICQ (zeroCot (E := E) a,zeroCot (E := F) b) =
      (cotExtChart (E := E) a).prod (cotExtChart (E := F) b) := extChartAt_prod _

/-- The split in the true cotangent charts is exactly the continuous
dual restriction, using both genuine inverse-base differentials. -/
theorem cotProductSplit_in_chart (a : M) (b : N) (z : CC)
    (hz : z.proj ∈ cotProductMarked (E := E) (F := F) a b) :
    (cotExtChart (E := E) a (cotProductSplit z).1,
      cotExtChart (E := F) b (cotProductSplit z).2) =
      splitPhaseCLM (cotExtChart (E := E×F) (a,b) z) := by
  have h₁ : (cotProductSplit z).1.proj ∈ (chartAt E a).source := hz.1
  have h₂ : (cotProductSplit z).2.proj ∈ (chartAt F b).source := hz.2
  rw [cotExt_apply,cotExt_apply,cotExt_apply,
    cotChart_explicit a (cotProductSplit z).1 h₁,
    cotChart_explicit b (cotProductSplit z).2 h₂,
    cotChart_explicit (a,b) z hz]
  let x := chartAt E a z.proj.1
  let y := chartAt F b z.proj.2
  let A : E →L[ℝ] E := mfderiv IE IE (chartAt E a).symm x
  let B : F →L[ℝ] F := mfderiv IF IF (chartAt F b).symm y
  let p : CDual (E×F) := z.snd
  change ((x,(dualSplit p).1.comp A),(y,(dualSplit p).2.comp B)) =
    splitPhaseCLM ((x,y),p.comp (mfderiv IB IB (chartAt (E×F) (a,b)).symm (x,y)))
  rw [nativeCotProduct_inverse_base_jet a b x y
    ((chartAt E a).map_source hz.1) ((chartAt F b).map_source hz.2),splitPhase_eval]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro u
      change p (A u,0) = p (A u,B 0)
      rw [map_zero]
  · apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change p (0,B v) = p (A 0,B v)
      rw [map_zero]

theorem cotProductJoin_in_chart (a : M) (b : N) (z : CA × CB)
    (h₁ : z.1.proj ∈ (chartAt E a).source) (h₂ : z.2.proj ∈ (chartAt F b).source) :
    cotExtChart (E := E×F) (a,b) (cotProductJoin z) =
      joinPhaseCLM (cotExtChart (E := E) a z.1,cotExtChart (E := F) b z.2) := by
  have H := cotProductSplit_in_chart a b (cotProductJoin z) ⟨h₁,h₂⟩
  rw [cotProductSplit_join] at H
  exact (joinPhase_split _).symm.trans (congrArg joinPhaseCLM H.symm)

#print axioms cotProductEquiv
#print axioms nativeCotProduct_inverse_base_jet
#print axioms cotProduct_target_chart
#print axioms cotProductSplit_in_chart
#print axioms cotProductJoin_in_chart
end CannasHarness.Smooth.Ch04ActualCotangentProduct
