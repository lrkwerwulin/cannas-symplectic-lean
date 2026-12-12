import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Original lagrangian condition, expressed as equality with the true symplectic
annihilator, not as an externally supplied complement. -/
def BookLagrangian (Ω : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V) : Prop :=
  ∀ x : V, x∈L ↔ ∀ u∈L, Ω u x=0

theorem BookLagrangian.isotropic {Ω : LinearMap.BilinForm ℝ V}
    {L : Submodule ℝ V} (h : BookLagrangian Ω L) (x y : L) :
    Ω x y=0 :=
  ((h y).mp y.property) x x.property

def BookTransverseLagrangians (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) :=
  {L : Submodule ℝ V // BookLagrangian Ω L ∧ IsCompl L₀ L}

/-- Positive definite symmetric real inner products in the original linear coordinates. -/
def BookPositiveMetrics (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  {G : LinearMap.BilinForm ℝ V // (∀ x y : V, G x y=G y x) ∧
    (∀ x : V, x≠0 → 0<G x x)}

theorem BookPositiveMetrics.nonnegative (G : BookPositiveMetrics V) (x : V) :
    0≤G.1 x x := by
  by_cases hx : x=0
  · rw [hx]
    simp
  · exact (G.2.2 x hx).le

/-- The actual pairing L→L₀* is l↦(a↦Ω(a,l)). -/
def bookLagrangianCrossPairing (Ω : LinearMap.BilinForm ℝ V)
    (L₀ L : Submodule ℝ V) : L→ₗ[ℝ] Module.Dual ℝ L₀ :=
  LinearMap.domRestrict₁₂ Ω.flip L L₀

theorem bookLagrangianCrossPairing_apply (Ω : LinearMap.BilinForm ℝ V)
    (L₀ L : Submodule ℝ V) (x : L) (y : L₀) :
    bookLagrangianCrossPairing Ω L₀ L x y=Ω y x := rfl

theorem bookLagrangianCrossPairing_injective {Ω : LinearMap.BilinForm ℝ V}
    {L₀ L : Submodule ℝ V} (hL₀ : BookLagrangian Ω L₀) (hd : Disjoint L₀ L) :
    Injective (bookLagrangianCrossPairing Ω L₀ L) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hx0 := LinearMap.mem_ker.mp hx
  have hxx : (x : V)∈L₀ := (hL₀ x).mpr (fun u hu =>
    congrArg (fun f : Module.Dual ℝ L₀ => f ⟨u,hu⟩) hx0)
  exact Subtype.ext ((Submodule.disjoint_def.mp hd) (x : V) hxx x.property)

theorem bookPositiveMetricDual_injective (G : BookPositiveMetrics V) :
    Injective G.1.flip := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  by_contra h
  have e : G.1 x x=0 := congrArg (fun f : Module.Dual ℝ V => f x) (LinearMap.mem_ker.mp hx)
  exact (ne_of_gt (G.2.2 x h)) e

variable [FiniteDimensional ℝ V]

/-- Nondegeneracy on both complements gives two injections into the opposite
duals and hence the actual pairing identification, with no assumed basis. -/
def bookLagrangianCrossPairingEquiv (Ω : LinearMap.BilinForm ℝ V)
    (L₀ L : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀) (hL : BookLagrangian Ω L)
    (hd : Disjoint L₀ L) : L≃ₗ[ℝ] Module.Dual ℝ L₀ := by
  have hi := bookLagrangianCrossPairing_injective hL₀ hd
  have hj := bookLagrangianCrossPairing_injective hL hd.symm
  have a := LinearMap.finrank_le_finrank_of_injective hi
  have b := LinearMap.finrank_le_finrank_of_injective hj
  rw [Subspace.dual_finrank_eq] at a b
  have hdim : finrank ℝ L=finrank ℝ (Module.Dual ℝ L₀) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm a b
  exact LinearMap.linearEquivOfInjective _ hi hdim

theorem bookLagrangianCrossPairingEquiv_apply (Ω : LinearMap.BilinForm ℝ V)
    (L₀ L : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀) (hL : BookLagrangian Ω L)
    (hd : Disjoint L₀ L) (x : L) (a : L₀) :
    bookLagrangianCrossPairingEquiv Ω L₀ L hL₀ hL hd x a=Ω a x := rfl

/-- The actual map x↦G(·,x) from a positive metric. -/
def bookPositiveMetricDualEquiv (G : BookPositiveMetrics V) :
    V≃ₗ[ℝ] Module.Dual ℝ V :=
  LinearMap.linearEquivOfInjective _ (bookPositiveMetricDual_injective G)
    (Subspace.dual_finrank_eq).symm

theorem bookPositiveMetricDualEquiv_apply (G : BookPositiveMetrics V) (x a : V) :
    bookPositiveMetricDualEquiv G x a=G.1 a x := rfl

/-- The uniquely normalized linear map taking x∈L₀ into the target L. -/
def bookLagrangianMetricBridge (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) : L₀≃ₗ[ℝ] L.1 :=
  (bookPositiveMetricDualEquiv G).trans
    (bookLagrangianCrossPairingEquiv Ω L₀ L.1 hL₀ L.2.1 L.2.2.disjoint).symm

theorem bookLagrangianMetricBridge_pair (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) (a x : L₀) :
    Ω a (bookLagrangianMetricBridge Ω L₀ hL₀ L G x)=G.1 a x := by
  let E := bookLagrangianCrossPairingEquiv Ω L₀ L.1 hL₀ L.2.1 L.2.2.disjoint
  exact congrArg (fun f : Module.Dual ℝ L₀ => f a) (E.apply_symm_apply (bookPositiveMetricDualEquiv G x))

#print axioms bookLagrangianCrossPairingEquiv
#print axioms bookPositiveMetricDualEquiv
#print axioms bookLagrangianMetricBridge_pair
end CannasHarness.Smooth.HW09ActualPsi
