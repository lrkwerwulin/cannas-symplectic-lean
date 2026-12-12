import CannasHarness.Chapter28CanonicalOrbitCotangentFiber

/-! The canonical transverse momentum is the actual symplectic perfect
pairing followed by the dual of the actual orbit linear map. Its range
is literally the annihilator of the actual stabilizer tangent kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28CanonicalTransverseMomentum
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
variable {V D : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup D] [Module ℝ D]

def transverseMomentum (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) : T →ₗ[ℝ] Module.Dual ℝ D :=
  O.rangeRestrict.dualMap.comp (transverseDual B hn O.range T hT).toLinearMap

/-- Exact original sign: momentum derivative in normal direction t is
 B(Oa,t), consistently with i_(Oa) omega=dH_a. -/
theorem transverseMomentum_apply (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) (t : T) (a : D) :
    transverseMomentum B hn O T hT t a = B (O a) t.val := rfl

theorem transverseMomentum_injective (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) :
    Injective (transverseMomentum B hn O T hT) :=
  (LinearMap.dualMap_injective_of_surjective O.surjective_rangeRestrict).comp
    (transverseDual B hn O.range T hT).injective

/-- Exact equality, not just inclusion in the announced momentum target. -/
theorem transverseMomentum_range (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) :
    (transverseMomentum B hn O T hT).range = O.ker.dualAnnihilator := by
  unfold transverseMomentum
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ O.surjective_rangeRestrict,
    LinearMap.ker_rangeRestrict]

/-- Actual transverse momentum coordinates T≃ann(ker O), not an
unrelated dimension-based isomorphism or an assumed local moment chart. -/
def transverseMomentumEquiv (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) : T ≃ₗ[ℝ] O.ker.dualAnnihilator := by
  let F := transverseMomentum B hn O T hT
  let A : T →ₗ[ℝ] O.ker.dualAnnihilator := F.codRestrict _ (fun t ↦ by
    rw [← transverseMomentum_range B hn O T hT]
    exact ⟨t,rfl⟩)
  apply LinearEquiv.ofBijective A
  constructor
  · intro t s h
    exact transverseMomentum_injective B hn O T hT (congrArg Subtype.val h)
  · intro a
    have ha : a.val ∈ F.range := (transverseMomentum_range B hn O T hT).symm ▸ a.property
    obtain ⟨t,ht⟩ := ha
    exact ⟨t,Subtype.ext ht⟩

theorem transverseMomentumEquiv_actual (B : BilinForm ℝ V) (hn : B.Nondegenerate) (O : D →ₗ[ℝ] V)
    (T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal O.range)) (t : T) (a : D) :
    (transverseMomentumEquiv B hn O T hT t).val a = B (O a) t.val := rfl
end CannasHarness.Chapter28CanonicalTransverseMomentum
