import CannasHarness.Chapter28CanonicalAnnProductProjection
import CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
import Mathlib.Topology.Homeomorph.Quotient

/-! True smaller ann-product H-relation, quotient and transport to the
unchanged same-canonical associated quotient. Every H map is the literal
original (g,ell,w) |-> (g h^-1,ell,rho(h)w), not an abstract substitute. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAnnProductQuotient
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28CanonicalAnnProductProjection
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Actual fiber transport intertwines the literal full-H operators. -/
theorem annFiber_transport_full_H (h : ↥(ψ.stabilizer p)) (s : Fiber) :
    canonicalNormalFiberEquiv S hn (actualBalancedFiberMap S.W S.slice_invariant h s) =
      normalLinearMap (C := C) h (canonicalNormalFiberEquiv S hn s) := by
  apply Subtype.ext
  exact canonicalNormalFiberEquiv_full_H S hn h s.1 s.2

/-- The true smaller ann-domain is invariant under every actual H. -/
theorem annProductOpen_full_H (h : ↥(ψ.stabilizer p)) (s : Fiber) :
    actualBalancedFiberMap S.W S.slice_invariant h s ∈ annProductOpen S hn C T ↔
      s ∈ annProductOpen S hn C T := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  change canonicalNormalFiberEquiv S hn (actualBalancedFiberMap S.W S.slice_invariant h s) ∈ T.normalDomain ↔
    canonicalNormalFiberEquiv S hn s ∈ T.normalDomain
  rw [annFiber_transport_full_H S hn C]
  exact T.normal_invariant h _

/-- Actual balanced full-H map on the true smaller source. -/
def annBalancedMap (h : ↥(ψ.stabilizer p)) (z : G×annProductOpen S hn C T) :
    G×annProductOpen S hn C T :=
  (z.1*h.val⁻¹,⟨actualBalancedFiberMap S.W S.slice_invariant h z.2.val,
    (annProductOpen_full_H S hn C T h z.2.val).mpr z.2.property⟩)

/-- Original ambient balanced map and the small source map are identical
under actual inclusion, not just equal as orbit classes. -/
theorem annBalancedMap_inclusion (h : ↥(ψ.stabilizer p)) (z : G×annProductOpen S hn C T) :
    annProductInclusion S hn C T (annBalancedMap S hn C T h z) =
      actualBalancedSourceMap S.W S.slice_invariant h (annProductInclusion S hn C T z) := rfl

/-- Actual full-H source maps are conjugate through the constructed
linear source transport, preserving the same original G variable. -/
theorem annBalancedMap_transport (h : ↥(ψ.stabilizer p)) (z : G×annProductOpen S hn C T) :
    annProductSourceHomeomorph S hn C T (annBalancedMap S hn C T h z) =
      nativeAssociatedMap T h (annProductSourceHomeomorph S hn C T z) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact annFiber_transport_full_H S hn C h z.2.val

/-- The actual ann-product projection is constant on each full-H map. -/
theorem annBalancedMap_projection (h : ↥(ψ.stabilizer p)) (z : G×annProductOpen S hn C T) :
    annProductProjection S hn C T (annBalancedMap S hn C T h z) = annProductProjection S hn C T z := by
  change tubeProjection T (annProductSourceHomeomorph S hn C T (annBalancedMap S hn C T h z)) = _
  rw [annBalancedMap_transport S hn C T]
  exact nativeAssociatedMap_projection T h _

/-- EXACT actual full-H fibers, not a homeomorphism with unknown relation. -/
theorem annProductProjection_fiber (x y : G×annProductOpen S hn C T) :
    annProductProjection S hn C T x = annProductProjection S hn C T y ↔
      ∃ h : ↥(ψ.stabilizer p), y = annBalancedMap S hn C T h x := by
  constructor
  · intro hq
    obtain ⟨h,hh⟩ := equal_projection_full_H T
      (annProductSourceHomeomorph S hn C T x) (annProductSourceHomeomorph S hn C T y) hq
    refine ⟨h,(annProductSourceHomeomorph S hn C T).injective ?_⟩
    exact hh.trans (annBalancedMap_transport S hn C T h x).symm
  · rintro ⟨h,rfl⟩
    exact (annBalancedMap_projection S hn C T h x).symm

/-- Literal relation pulled back along the actual source homeomorphism.
Its equality with the actual full-H fiber relation is proved next. -/
def annProductRelation : Setoid (G×annProductOpen S hn C T) :=
  Setoid.comap (annProductSourceHomeomorph S hn C T) T.relation

/-- This literal new quotient relation is EXACTLY actual full-H orbits. -/
theorem annProductRelation_actual (x y : G×annProductOpen S hn C T) :
    (annProductRelation S hn C T) x y ↔
      ∃ h : ↥(ψ.stabilizer p), y = annBalancedMap S hn C T h x := by
  have h : (annProductRelation S hn C T) x y ↔
      annProductProjection S hn C T x = annProductProjection S hn C T y :=
    by
      constructor
      · intro hr
        exact Quotient.sound (show T.relation (annProductSourceHomeomorph S hn C T x)
          (annProductSourceHomeomorph S hn C T y) from hr)
      · intro hq
        have hOld : tubeProjection T (annProductSourceHomeomorph S hn C T x) =
            tubeProjection T (annProductSourceHomeomorph S hn C T y) := hq
        have hr : T.relation (annProductSourceHomeomorph S hn C T x)
            (annProductSourceHomeomorph S hn C T y) := Quotient.exact hOld
        exact hr
  exact h.trans (annProductProjection_fiber S hn C T x y)

/-- Actual new ann-product quotient. -/
abbrev AnnProductQuotient := Quotient (annProductRelation S hn C T)

/-- Genuine quotient homeomorphism induced by the actual source map;
not a new unidentified quotient or a supplied quotient comparison. -/
def annProductQuotientHomeomorph : AnnProductQuotient S hn C T ≃ₜ TubeQuotient T :=
  Homeomorph.Quotient.congr (annProductSourceHomeomorph S hn C T) (fun _ _ ↦ Iff.rfl)

/-- On actual representatives the quotient comparison is exactly the
constructed native ann-product projection. -/
theorem annProductQuotientHomeomorph_representative (z : G×annProductOpen S hn C T) :
    annProductQuotientHomeomorph S hn C T (Quotient.mk (annProductRelation S hn C T) z) =
      annProductProjection S hn C T z := rfl

end CannasHarness.Chapter28CanonicalAnnProductQuotient
