import CannasHarness.Chapter30ActualMarkedSmoothBundleInverse
import CannasHarness.Chapter30ActualOriginalEquivariantSymplecticFirstJet
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Bundle the preceding true inverse as a total-space diffeomorphism
over the common original base. Both fibrewise linear directions
preserve the native tangent marking and the native symplectic forms
and intertwine the whole original group action on moving fibres. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

section Total
variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Two-sided inverse laws on the actual two bundle total
spaces are the true pointwise inverse laws at the same base. -/
theorem actual_markedLinearInverse_total_inverseLaws
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (hI : ∀ z, (L z).IsInvertible) :
    LeftInverse (actualMarkedLinearTotalMap i₁ i₀ (actualMarkedLinearFibreInverse L))
      (actualMarkedLinearTotalMap i₀ i₁ L) ∧
    RightInverse (actualMarkedLinearTotalMap i₁ i₀ (actualMarkedLinearFibreInverse L))
      (actualMarkedLinearTotalMap i₀ i₁ L) := by
  refine ⟨?_,?_⟩
  · intro t
    exact congrArg (fun v : E ↦ (⟨t.proj,v⟩ : ActualMarkedTangentBundle i₀))
      ((hI t.proj).inverse_apply_self t.2)
  · intro t
    exact congrArg (fun v : F ↦ (⟨t.proj,v⟩ : ActualMarkedTangentBundle i₁))
      ((hI t.proj).self_apply_inverse t.2)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [IsManifold 𝓘(ℝ,W) ∞ Z] [FiniteDimensional ℝ E]

/-- A true C-infinity diffeomorphism of the two marked tangent
pullback total spaces, covering the identity of the same Z. -/
def actualMarkedBundleDiffeomorph
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (hI : ∀ z, (L z).IsInvertible) :
    Diffeomorph ((IZ).prod IM) ((IZ).prod IN) (ActualMarkedTangentBundle i₀) (ActualMarkedTangentBundle i₁) ∞ :=
  { toEquiv :=
      { toFun := actualMarkedLinearTotalMap i₀ i₁ L
        invFun := actualMarkedLinearTotalMap i₁ i₀ (actualMarkedLinearFibreInverse L)
        left_inv := (actual_markedLinearInverse_total_inverseLaws i₀ i₁ L hI).1
        right_inv := (actual_markedLinearInverse_total_inverseLaws i₀ i₁ L hI).2 }
    contMDiff_toFun := hL
    contMDiff_invFun := actual_markedLinearInverse_total_contMDiff i₀ i₁ L hL hI }

end Total

section Covariance
variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Exact inverse covariance is over the translated point
a(g,z) with the original derivatives, not a fixed vector space
representation replacing the genuine native fibres. -/
theorem actual_markedLinearInverse_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (hI : ∀ z, (L z).IsInvertible)
    (hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ L) :
    ActualMarkedLinearCovariance a b₁ b₀ i₁ i₀ (actualMarkedLinearFibreInverse L) := by
  intro g z v
  let w := a.action g z
  apply (hI w).injective
  change L w ((L w).inverse (actualMarkedSpatialActionJet b₁ i₁ g z v)) =
    L w (actualMarkedSpatialActionJet b₀ i₀ g z ((L z).inverse v))
  rw [(hI w).self_apply_inverse,hCov g z ((L z).inverse v),(hI z).self_apply_inverse]

/-- Literal total-space covariance over the same moving mark. -/
theorem actual_markedLinearTotalMap_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ L)
    (g : G) (t : ActualMarkedTangentBundle i₀) :
    actualMarkedLinearTotalMap i₀ i₁ L (actualMarkedNativeTangentAction a b₀ i₀ (g,t)) =
      actualMarkedNativeTangentAction a b₁ i₁ (g,actualMarkedLinearTotalMap i₀ i₁ L t) :=
  congrArg (fun v : F ↦ (⟨a.action g t.proj,v⟩ : ActualMarkedTangentBundle i₁))
    (hCov g t.proj t.2)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The exact reverse fibre map respects both the original
marking and the original symplectic pairing. -/
theorem actual_markedLinearInverse_marked_symplectic
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N) (L : Z→E→L[ℝ]F)
    (hI : ∀ z, (L z).IsInvertible)
    (hMark : ∀ (z : Z) (w : W), L z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w)
    (hForm : ∀ (z : Z) (v w : E),
      Form.eval₂ ω₁.form (i₁ z) (L z v) (L z w) = Form.eval₂ ω₀.form (i₀ z) v w) :
    (∀ (z : Z) (w : W), actualMarkedLinearFibreInverse L z (actualMarkedEmbeddingJet i₁ z w) =
      actualMarkedEmbeddingJet i₀ z w) ∧
      ∀ (z : Z) (v w : F), Form.eval₂ ω₀.form (i₀ z) (actualMarkedLinearFibreInverse L z v)
        (actualMarkedLinearFibreInverse L z w) = Form.eval₂ ω₁.form (i₁ z) v w := by
  refine ⟨?_,?_⟩
  · intro z w
    change (L z).inverse (actualMarkedEmbeddingJet i₁ z w) = actualMarkedEmbeddingJet i₀ z w
    rw [← hMark z w,(hI z).inverse_apply_self]
  · intro z v w
    change Form.eval₂ ω₀.form (i₀ z) ((L z).inverse v) ((L z).inverse w) =
      Form.eval₂ ω₁.form (i₁ z) v w
    simpa only [(hI z).self_apply_inverse] using (hForm z ((L z).inverse v) ((L z).inverse w)).symm

end Covariance

section Original
variable {D G W Z E M F N : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [IsManifold 𝓘(ℝ,W) ∞ Z] [FiniteDimensional ℝ W] [T2Space Z] [SecondCountableTopology Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [FiniteDimensional ℝ F]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- The actual no-supplied-L first jet extends to two jointly
smooth inverse total maps over the identity of the common marked
base. This is still a tangent-bundle comparison, not an ambient map. -/
theorem exists_actual_original_equivariant_symplectic_bundleDiffeomorph
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (hi₀ : IsSmoothEmbedding (E:=E) (F:=W) (i₀ : Z→M))
    (hi₁ : IsSmoothEmbedding (E:=F) (F:=W) (i₁ : Z→N))
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form)
    (hc : ActualMarkedCoisotropic i₀ ω₀) (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ (A : Z→E→L[ℝ]F)
        (Φ : Diffeomorph ((IZ).prod IM) ((IZ).prod IN)
          (ActualMarkedTangentBundle i₀) (ActualMarkedTangentBundle i₁) ∞),
      (∀ t, Φ t = actualMarkedLinearTotalMap i₀ i₁ A t) ∧
      (∀ t, Φ.symm t = actualMarkedLinearTotalMap i₁ i₀ (actualMarkedLinearFibreInverse A) t) ∧
      ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ A ∧
      ActualMarkedLinearCovariance a b₁ b₀ i₁ i₀ (actualMarkedLinearFibreInverse A) ∧
      (∀ (g : G) (t : ActualMarkedTangentBundle i₀),
        Φ (actualMarkedNativeTangentAction a b₀ i₀ (g,t)) =
          actualMarkedNativeTangentAction a b₁ i₁ (g,Φ t)) ∧
      (∀ (g : G) (t : ActualMarkedTangentBundle i₁),
        Φ.symm (actualMarkedNativeTangentAction a b₁ i₁ (g,t)) =
          actualMarkedNativeTangentAction a b₀ i₀ (g,Φ.symm t)) ∧
      (∀ (z : Z) (w : W), A z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w ∧
        actualMarkedLinearFibreInverse A z (actualMarkedEmbeddingJet i₁ z w) = actualMarkedEmbeddingJet i₀ z w) ∧
      (∀ (z : Z) (v w : E), Form.eval₂ ω₁.form (i₁ z) (A z v) (A z w) = Form.eval₂ ω₀.form (i₀ z) v w) ∧
      (∀ (z : Z) (v w : F), Form.eval₂ ω₀.form (i₀ z) (actualMarkedLinearFibreInverse A z v)
        (actualMarkedLinearFibreInverse A z w) = Form.eval₂ ω₁.form (i₁ z) v w) := by
  obtain ⟨A,hA,hCov,hJ⟩ :=
    exists_actual_original_equivariant_symplectic_firstJet a b₀ b₁ i₀ i₁ hi₀ hi₁ he₀ he₁
      ω₀ ω₁ hω₀ hω₁ hCommon hc hDim
  have hI (z : Z) : (A z).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (A z).toLinearMap (hJ z).1).toContinuousLinearEquiv,rfl⟩
  let Φ := actualMarkedBundleDiffeomorph i₀ i₁ A hA hI
  have hMark (z : Z) (w : W) := (hJ z).2.1 w
  have hForm (z : Z) (v w : E) := (hJ z).2.2 v w
  obtain ⟨hInvMark,hInvForm⟩ := actual_markedLinearInverse_marked_symplectic i₀ i₁ ω₀ ω₁ A hI hMark hForm
  have hInvCov := actual_markedLinearInverse_covariance a b₀ b₁ i₀ i₁ A hI hCov
  exact ⟨A,Φ,fun _ ↦ rfl,fun _ ↦ rfl,hCov,hInvCov,
    actual_markedLinearTotalMap_covariance a b₀ b₁ i₀ i₁ A hCov,
    actual_markedLinearTotalMap_covariance a b₁ b₀ i₁ i₀ (actualMarkedLinearFibreInverse A) hInvCov,
    fun z w ↦ ⟨hMark z w,hInvMark z w⟩,hForm,hInvForm⟩

end Original

#print axioms actual_markedLinearInverse_total_inverseLaws
#print axioms actualMarkedBundleDiffeomorph
#print axioms actual_markedLinearInverse_covariance
#print axioms actual_markedLinearTotalMap_covariance
#print axioms actual_markedLinearInverse_marked_symplectic
#print axioms exists_actual_original_equivariant_symplectic_bundleDiffeomorph
end CannasHarness.Smooth.Ch30ActualMarkedBundles
