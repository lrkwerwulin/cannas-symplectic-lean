import CannasHarness.Chapter22ActualHW17AdjointGenerator
import CannasHarness.Chapter22ActualHW17KksCoadjointVelocity
import CannasHarness.Chapter22ActualHW17CoadjointStabilizerVelocities

/-! Put the signed KKS form on the literal image of the differential of the
actual native coadjoint orbit map. Identify its precursor radical with
actual stabilizer velocities, without claiming an immersed orbit atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local instance hw17NativeLieThree : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)

local notation "D" => (E →L[ℝ] ℝ)
local notation "𝔤" => GroupLieAlgebra I G

/-- The original continuous covector read as an algebraic covector on the
same native tangent space. This changes no values. -/
def nativeCovectorDrop : D →ₗ[ℝ] Module.Dual ℝ 𝔤 where
  toFun ξ := ξ.toLinearMap
  map_add' _ _ := by apply LinearMap.ext; intro _; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro _; rfl

omit [LieGroup I ∞ G] [I.Boundaryless] [CompleteSpace E] in
theorem nativeCovectorDrop_injective :
    Function.Injective (nativeCovectorDrop (G := G) I) := by
  intro ξ η he
  apply ContinuousLinearMap.ext
  intro Y
  exact LinearMap.congr_fun he Y

def nativeOrbitDerivative (ξ : D) : 𝔤 →ₗ[ℝ] D :=
  (actualCoadjointOrbitDerivative (G := G) I ξ).toLinearMap

theorem nativeOrbitDerivative_drop (ξ : D) (X : 𝔤) :
    nativeCovectorDrop (G := G) I (nativeOrbitDerivative (G := G) I ξ X) =
      Kks.coadjointVelocityMap 𝔤 (nativeCovectorDrop (G := G) I ξ) X := by
  apply LinearMap.ext
  intro Y
  exact homework17_2_actual_coadjoint_generator I ξ X Y

/-- Equality between the signed scalar-form radical and the true tangents
to curves in the stabilizer near the identity. No subgroup smooth structure
is part of this assertion. -/
theorem nativeKksRadical_iff_actual_stabilizer_curve (ξ : D) (X : 𝔤) :
    X ∈ LinearMap.ker (Kks.signedPairing 𝔤 (nativeCovectorDrop (G := G) I ξ)) ↔
      ∃ γ : ℝ → G, γ 0 = 1 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ actualCoadjointStabilizer (G := G) I ξ) ∧
        HasMFDerivAt 𝓘(ℝ,ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  rw [← actualCoadjointStabilizer_velocity_iff I,
    Kks.signedPairing_kernel_eq_velocity_kernel,LinearMap.mem_ker,← nativeOrbitDerivative_drop I]
  constructor
  · intro h
    apply nativeCovectorDrop_injective (G := G) I
    rw [map_zero]
    exact h
  · intro h
    change nativeOrbitDerivative (G := G) I ξ X = 0 at h
    rw [h,map_zero]

abbrev NativeVelocitySubspace (ξ : D) := LinearMap.range (nativeOrbitDerivative (G := G) I ξ)

def nativeOrbitVelocity (ξ : D) (X : 𝔤) : NativeVelocitySubspace (G := G) I ξ :=
  ⟨nativeOrbitDerivative (G := G) I ξ X,⟨X,rfl⟩⟩

private def nativeToAlgebraicRange (ξ : D) :
    NativeVelocitySubspace (G := G) I ξ →ₗ[ℝ]
      Kks.VelocitySubspace 𝔤 (nativeCovectorDrop (G := G) I ξ) where
  toFun v := ⟨nativeCovectorDrop (G := G) I v.val, by
    obtain ⟨X,he⟩ := v.property
    exact ⟨X,(nativeOrbitDerivative_drop I ξ X).symm.trans (congrArg (nativeCovectorDrop I) he)⟩⟩
  map_add' _ _ := by
    apply Subtype.ext
    exact (nativeCovectorDrop (G := G) I).map_add _ _
  map_smul' _ _ := by
    apply Subtype.ext
    exact (nativeCovectorDrop (G := G) I).map_smul _ _

/-- The two literal ranges are identified by the values of covectors. -/
def nativeToAlgebraicRangeEquiv (ξ : D) :
    NativeVelocitySubspace (G := G) I ξ ≃ₗ[ℝ]
      Kks.VelocitySubspace 𝔤 (nativeCovectorDrop (G := G) I ξ) :=
  LinearEquiv.ofBijective (nativeToAlgebraicRange (G := G) I ξ) ⟨by
    intro v w h
    apply Subtype.ext
    apply nativeCovectorDrop_injective (G := G) I
    exact congrArg Subtype.val h, by
    intro v
    obtain ⟨X,he⟩ := v.property
    refine ⟨nativeOrbitVelocity I ξ X,Subtype.ext ?_⟩
    exact (nativeOrbitDerivative_drop I ξ X).trans he⟩

@[simp] theorem nativeToAlgebraicRangeEquiv_generator (ξ : D) (X : 𝔤) :
    nativeToAlgebraicRangeEquiv (G := G) I ξ (nativeOrbitVelocity I ξ X) =
      Kks.actualVelocity 𝔤 (nativeCovectorDrop (G := G) I ξ) X :=
  Subtype.ext (nativeOrbitDerivative_drop I ξ X)

/-- The actual signed bilinear form on the differential image. -/
def actualNativeVelocityKksForm (ξ : D) :
    NativeVelocitySubspace (G := G) I ξ →ₗ[ℝ] NativeVelocitySubspace (G := G) I ξ →ₗ[ℝ] ℝ :=
  let e := (nativeToAlgebraicRangeEquiv (G := G) I ξ).toLinearMap
  ((Kks.form 𝔤 (nativeCovectorDrop (G := G) I ξ)).compl₂ e).comp e

theorem actualNativeVelocityKksForm_generator (ξ : D) (X Y : 𝔤) :
    actualNativeVelocityKksForm (G := G) I ξ (nativeOrbitVelocity I ξ X) (nativeOrbitVelocity I ξ Y) =
      ξ (show E from (⁅X,Y⁆ : 𝔤)) := by
  change Kks.form 𝔤 (nativeCovectorDrop (G := G) I ξ)
    (nativeToAlgebraicRangeEquiv I ξ (nativeOrbitVelocity I ξ X))
    (nativeToAlgebraicRangeEquiv I ξ (nativeOrbitVelocity I ξ Y)) = _
  rw [nativeToAlgebraicRangeEquiv_generator,nativeToAlgebraicRangeEquiv_generator,Kks.form_on_generators]
  rfl

theorem actualNativeVelocityKksForm_alternating (ξ : D) (v : NativeVelocitySubspace (G := G) I ξ) :
    actualNativeVelocityKksForm (G := G) I ξ v v = 0 :=
  Kks.form_alternating _ _ _

theorem actualNativeVelocityKksForm_nondegenerate (ξ : D)
    {v : NativeVelocitySubspace (G := G) I ξ}
    (hv : ∀ w : NativeVelocitySubspace (G := G) I ξ, actualNativeVelocityKksForm (G := G) I ξ v w = 0) :
    v = 0 := by
  let e := nativeToAlgebraicRangeEquiv (G := G) I ξ
  apply e.injective
  rw [map_zero]
  apply Kks.form_nondegenerate
  intro a
  obtain ⟨w,rfl⟩ := e.surjective a
  exact hv w

#print axioms nativeOrbitDerivative_drop
#print axioms nativeKksRadical_iff_actual_stabilizer_curve
#print axioms nativeToAlgebraicRangeEquiv_generator
#print axioms actualNativeVelocityKksForm_generator
#print axioms actualNativeVelocityKksForm_alternating
#print axioms actualNativeVelocityKksForm_nondegenerate
end CannasHarness.Smooth.Ch22HW17.NativeGroup
