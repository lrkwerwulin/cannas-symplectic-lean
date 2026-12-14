import CannasHarness.HW23ActualBorelRelativeDescent
import CannasHarness.HW23ActualBorelRelativeHOne

/-! HW23(2c), footnote 20: the induced map on the actual relative degree-one
singular kernel/range quotients is an additive equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000

noncomputable section
open Set Function
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelRelativeHOneIso

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelRelativeHOne
open CannasHarness.Smooth.HW23ActualBorelVerticalNormalization
open CannasHarness.Smooth.HW23ActualBorelRelativeDescent
open CannasHarness.Ch17ActualKodairaThurston

private theorem actualContraction_pathConnected {E : Type*} [TopologicalSpace E]
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀) :
    PathConnectedSpace E := by
  have h (x : E) : Joined x e₀ :=
    ⟨⟨⟨fun t ↦ D (t,x),D.continuous.comp (continuous_id.prodMk continuous_const)⟩,h₀ x,h₁ x⟩⟩
  exact ⟨⟨e₀⟩,fun x y ↦ (h x).trans (h y).symm⟩

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)
  (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
  (K : Type*) [AddCommGroup K]

include opens charts covers D e₀ h₀ h₁ in
/-- Each upstairs class has an actual closed representative pulled back
from downstairs. The correction is the genuine relative zero-cochain
coboundary, i.e. exactly an element of the old quotient's denominator. -/
theorem actualBorelRelativeHOnePullback_surjective (A : Set (OrbitSpace G P)) :
    Surjective (actualBorelRelativeHOnePullback G P E K A) := by
  let W := borelProjection G P E ⁻¹' A
  let p := actualBorelEdgeProjection G P E
  have hp : MapsTo p W A := fun _ h ↦ h
  intro ξ
  obtain ⟨c,rfl⟩ :=
    (QuotientAddGroup.mk'_surjective (actualRelativeDeltaIntoCocycles (K := K) W).range) ξ
  have hc : actualEdgeCocycle c.val.val := (actualRelativeDeltaOne_zero_iff W c.val).mp c.property
  have hA (e : KTSingularSimplex (BorelSpace G P E) 1)
      (he : ∀ t, borelProjection G P E (e t) ∈ A) : c.val.val e = 0 :=
    c.val.property e he
  obtain ⟨u,hu,huc,hurel,huvert⟩ :=
    actualBorelVerticalContraction_relativeNormalize G P E opens charts covers D e₀ h₀ h₁
      A c.val.val hc hA
  obtain ⟨d,hd,hdrel,hde⟩ :=
    actualBorelNormalizedRelativeEdge_descends G P E opens charts covers D e₀ h₀ h₁ A
      (c.val.val - actualEdgeCoboundary u) huc hurel huvert
  let dc : ActualRelativeCochain (OrbitSpace G P) A K 1 := ⟨d,hdrel⟩
  let dz : ActualRelativeCocyclesOne (K := K) A :=
    ⟨dc,(actualRelativeDeltaOne_zero_iff A dc).mpr hd⟩
  let uv : ActualRelativeCochain (BorelSpace G P E) W K 0 :=
    actualRelativeVertexCochain W u (fun q hq ↦ hu q hq)
  refine ⟨actualRelativeHOneClass A dz,?_⟩
  change actualRelativeHOnePullback W A p hp (actualRelativeHOneClass A dz) =
    actualRelativeHOneClass W c
  rw [actualRelativeHOnePullback_class]
  let R := (actualRelativeDeltaIntoCocycles (K := K) W).range
  change QuotientAddGroup.mk' R (actualRelativeCocyclesPullback W A p hp dz) =
    QuotientAddGroup.mk' R c
  apply (QuotientAddGroup.mk'_eq_mk' R).mpr
  refine ⟨actualRelativeDeltaIntoCocycles W uv,⟨uv,rfl⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change actualEdgePullback p d + actualEdgeCoboundary u = c.val.val
  exact (congrArg (fun v ↦ v + actualEdgeCoboundary u) hde).trans (sub_add_cancel _ _)

include opens charts covers D e₀ h₀ h₁ in
/-- Bijectivity of the actual projection pullback, deriving the path-connected
fiber required for the existing injectivity proof from the same contraction. -/
theorem actualBorelRelativeHOnePullback_bijective (A : Set (OrbitSpace G P)) :
    Bijective (actualBorelRelativeHOnePullback G P E K A) := by
  letI : PathConnectedSpace E := actualContraction_pathConnected D e₀ h₀ h₁
  exact ⟨actualBorelRelativeHOnePullback_injective G P E opens charts covers K A,
    actualBorelRelativeHOnePullback_surjective G P E opens charts covers D e₀ h₀ h₁ K A⟩

include opens charts covers D e₀ h₀ h₁ in
/-- The underlying map is the original projection pullback on the same
relative singular cochains. Specializing to the empty subspace gives H¹. -/
def actualBorelRelativeHOneAddEquiv (A : Set (OrbitSpace G P)) :
    ActualRelativeHOne (OrbitSpace G P) A K ≃+
      ActualRelativeHOne (BorelSpace G P E) (borelProjection G P E ⁻¹' A) K :=
  AddEquiv.ofBijective (actualBorelRelativeHOnePullback G P E K A)
    (actualBorelRelativeHOnePullback_bijective G P E opens charts covers D e₀ h₀ h₁ K A)

include opens charts covers D e₀ h₀ h₁ in
theorem actualBorelRelativeHOneAddEquiv_apply (A : Set (OrbitSpace G P))
    (x : ActualRelativeHOne (OrbitSpace G P) A K) :
    actualBorelRelativeHOneAddEquiv G P E opens charts covers D e₀ h₀ h₁ K A x =
      actualBorelRelativeHOnePullback G P E K A x :=
  rfl

#print axioms actualBorelRelativeHOnePullback_surjective
#print axioms actualBorelRelativeHOnePullback_bijective
#print axioms actualBorelRelativeHOneAddEquiv
#print axioms actualBorelRelativeHOneAddEquiv_apply
end CannasHarness.Smooth.HW23ActualBorelRelativeHOneIso
