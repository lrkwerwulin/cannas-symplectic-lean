import CannasHarness.Chapter04NativeProjectedGraphDerivative
import CannasHarness.Chapter04ActualNativeTwistedLagrangianImage

/-! Original §4.1, the actual projected restrictions and the symplectic
graph recipe on the exact already-constructed native image Y^σ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set Bundle Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap Ch04NativeProjectedGraph

universe u

variable {E F D X Y N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)
local notation "P" => (TX × TY)
local notation "S" => (nativeCotangentProductTwist : Diffeomorph I I P P ∞)

omit [TopologicalSpace N] in
theorem nativeTwistedImage_value_range (i : N → P) :
    Set.range (Subtype.val : NativeTwistedImage i → P) = S '' Set.range i := by
  have h : Set.range (Subtype.val : NativeTwistedImage i → P) =
      Set.range (nativeTwistedEmbedding i) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  exact h.trans (nativeTwistedEmbedding_range i)

theorem nativeTwistedImage_original_projected_graph_recipe
    (i : N → P) (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i)
    (hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum i) :
    letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
    ∀ (first : Diffeomorph ID IX (NativeTwistedImage i) TX ∞)
      (second : Diffeomorph ID IY (NativeTwistedImage i) TY ∞),
      (∀ z, first z = z.val.1) → (∀ z, second z = z.val.2) →
      let φ := projectionGraphMap first second
      Set.range (fun p : TX => (p,φ p)) = S '' Set.range i ∧
        ∀ (p : TX) (a : X) (b : Y),
          p.proj ∈ (chartAt E a).source → (φ p).proj ∈ (chartAt F b).source →
          ∀ u v : TangentSpace IX p,
            cotOriginalFactorCanonicalY b (φ p)
              (mfderiv IX IY φ p u) (mfderiv IX IY φ p v) =
              cotOriginalFactorCanonicalX a p u v := by
  letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
  intro first second hfirst hsecond
  let φ : Diffeomorph IX IY TX TY ∞ := projectionGraphMap first second
  let j : NativeTwistedImage i → P := Subtype.val
  have hj : ContMDiff ID I ∞ j := nativeTwistedImage_inclusion_smooth hi hs
  have hLag : nativeMarkedLagrangian (D := D) cotOriginalProductDifference j :=
    nativeTwistedImage_lagrangian hi hs hY
  refine ⟨(projectionGraphMap_range j first second hfirst hsecond).trans
    (nativeTwistedImage_value_range i),?_⟩
  intro p a b ha hb u v
  let z := first.symm p
  let J := mfderiv ID I j z
  let K := mfderiv IX ID first.symm p
  have hz : j z = (p,φ p) := projectionGraphMap_formula j first second hfirst hsecond p
  have hza : (j z).1.proj ∈ (chartAt E a).source := by rw [hz]; exact ha
  have hzb : (j z).2.proj ∈ (chartAt F b).source := by rw [hz]; exact hb
  have hu : J (K u) ∈ Set.range J := Set.mem_range_self (K u)
  have hv : J (K v) ∈ Set.range J := Set.mem_range_self (K v)
  have h := (hLag z a b hza hzb (J (K u))).1 hu (J (K v)) hv
  have hJu : J (K u) = (u,mfderiv IX IY φ p u) :=
    projectionGraphMap_native_jet j first second hfirst hsecond hj p u
  have hJv : J (K v) = (v,mfderiv IX IY φ p v) :=
    projectionGraphMap_native_jet j first second hfirst hsecond hj p v
  have h' := (congrArg₂ (cotOriginalProductDifference a b (j z)) hJu hJv).symm.trans h
  let c : P → ℝ := fun w => cotOriginalFactorCanonicalX a w.1 u v -
    cotOriginalFactorCanonicalY b w.2 (mfderiv IX IY φ p u) (mfderiv IX IY φ p v)
  have hc : c (j z) = 0 := h'
  have hp : c (p,φ p) = 0 := (congrArg c hz).symm.trans hc
  exact (sub_eq_zero.mp hp).symm

#print axioms nativeTwistedImage_value_range
#print axioms nativeTwistedImage_original_projected_graph_recipe
end CannasHarness.Smooth.Ch04ActualCotangentProduct
