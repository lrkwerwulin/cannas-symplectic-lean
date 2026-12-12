import CannasHarness.Chapter09NormalLocalRetraction
import CannasHarness.Chapter09TransportedAtlas
import CannasHarness.Chapter09NativeImmersionCriterion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalCotangentComplete
open Ch09NativeNormalFiber Ch09NormalBundleMaps Ch09NormalBundleTopology Ch09NormalLiftCharts
open Ch09NormalLocalRetraction Ch09NativeImmersionCriterion
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.prod IE IE)

/-- The tangent/normal dimensions give the exact constant model
change required by the historical native normal-atlas signature. -/
def normalModelEquiv (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) : E ≃L[ℝ] CotangentModel F :=
  (LinearEquiv.ofFinrankEq E (CotangentModel F) (by
    have hd : Module.finrank ℝ (StrongDual ℝ F)=Module.finrank ℝ F := by
      calc
        _ = Module.finrank ℝ (Module.Dual ℝ F) :=
          (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq.symm
        _ = Module.finrank ℝ F := Subspace.dual_finrank_eq
    change Module.finrank ℝ E=Module.finrank ℝ (F × StrongDual ℝ F)
    rw [Module.finrank_prod,hd]
    have hdim := hLag.2
    omega)).toContinuousLinearEquiv

/-- An actual manifold atlas on the EXISTING metric-normal topology. -/
@[implicit_reducible]
def nativeAtlas (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ChartedSpace E (OrthogonalNormalBundle S g) :=
  Ch09TransportedAtlas.chartedSpace (homeomorph S g w hLag) (normalModelEquiv S w hLag)

theorem native_manifold (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    IsManifold IE ∞ (OrthogonalNormalBundle S g) := by
  letI := cotangent_manifold (F := F) (N := N)
  exact Ch09TransportedAtlas.manifold (homeomorph S g w hLag) (normalModelEquiv S w hLag)

def nativeDiffeomorph (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    OrthogonalNormalBundle S g ≃ₘ⟮IE,IC⟯ CotangentBundle F N :=
  Ch09TransportedAtlas.diffeomorph (homeomorph S g w hLag) (normalModelEquiv S w hLag)

/-- The genuine ambient normal inclusion is C∞ for this atlas, not
an arbitrary smooth structure for which only the pairing is smooth. -/
theorem native_inclusion_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IE IZ ∞ (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M) := by
  letI := nativeAtlas S g w hLag
  have h : ambientLift S g w hLag ∘ nativeDiffeomorph S g w hLag=
      (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M) := by
    funext n
    exact congrArg Subtype.val (of_toCotangent S g w hLag n)
  rw [← h]
  exact (ambientLift_smooth S g w hLag).comp (nativeDiffeomorph S g w hLag).contMDiff

/-- The actual normal inclusion is an immersion. Its local smooth
left inverse is explicitly constructed on N×TM from the original
symplectic form and embedding derivative; no such inverse is supplied. -/
theorem native_inclusion_injective_mfderiv (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ∀ n : OrthogonalNormalBundle S g,
      Function.Injective (mfderiv IE IZ
        (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M) n) := by
  letI := nativeAtlas S g w hLag
  apply injective_mfderiv_of_local_retraction (nativeDiffeomorph S g w hLag)
    (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M)
    (native_inclusion_smooth S g w hLag)
  intro n
  exact ⟨extension S w n.1.1,extension_smoothAt S w n.1 n.2.1,extension_germ S g w hLag n⟩

theorem native_projection_smooth (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IE IF ∞ (fun n : OrthogonalNormalBundle S g => n.1.1) := by
  letI := nativeAtlas S g w hLag
  exact cotangent_proj_smooth.comp (nativeDiffeomorph S g w hLag).contMDiff

/-- Original Theorem9.1, in the actual historical normal/cotangent
bundle types, with an actual normal atlas, smooth immersed inclusion,
both smooth inverse maps and the literal canonical pairing formula.
Hausdorff is explicit, as in the book's manifold convention. -/
theorem theorem_9_1 (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) : lagrangianNormalCotangentStatement S g w := by
  intro hLag
  refine ⟨nativeAtlas S g w hLag,?_⟩
  letI := nativeAtlas S g w hLag
  letI := native_manifold S g w hLag
  refine ⟨inferInstance,?_,nativeDiffeomorph S g w hLag,normalCotangent S g w hLag,?_⟩
  · exact ⟨native_inclusion_smooth S g w hLag,native_inclusion_injective_mfderiv S g w hLag⟩
  · intro p v
    exact ⟨toCotangent_point S g w hLag p v,normalCotangent_apply S g w hLag p v⟩

#print axioms native_manifold
#print axioms native_inclusion_smooth
#print axioms native_inclusion_injective_mfderiv
#print axioms native_projection_smooth
#print axioms theorem_9_1
end CannasHarness.Smooth.Ch09NormalCotangentComplete
