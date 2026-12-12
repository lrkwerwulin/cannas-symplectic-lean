import CannasHarness.CodexAIGCNormalBundle
import CannasHarness.Expansion3000.Orthogonal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
namespace CannasHarness.Smooth.Ch09NormalLinear
open CannasHarness.Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual normal quotient has the canonical symplectic pairing
with the Lagrangian tangent subspace; no metric occurs in this map. -/
def quotientPairing (Ω : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (hbij : Function.Bijective Ω) (hU : CannasHarness.Linear.IsLagrangian Ω U) :
    (V ⧸ U) ≃ₗ[ℝ] Module.Dual ℝ U :=
  (Submodule.quotEquivOfEq U (orthogonal Ω U) hU).trans
    (quotientOrthogonalEquivDual hbij U)

theorem quotientPairing_mk (Ω : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (hbij : Function.Bijective Ω) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (v : V) (u : U) :
    quotientPairing Ω U hbij hU (Submodule.Quotient.mk v) u=Ω v u := rfl

variable [FiniteDimensional ℝ V]

/-- Positivity gives a real complement for any tangent subspace, not
a supplied choice of metric-normal representatives. -/
theorem metric_complement (g : LinearMap.BilinForm ℝ V) (hg : g.IsSymm)
    (hp : ∀ v : V, v≠0 → 0<g v v) (U : Submodule ℝ V) :
    IsCompl U (g.orthogonal U) := by
  apply g.isCompl_orthogonal_of_restrict_nondegenerate hg.isRefl
  constructor
  · intro u hu
    apply Subtype.ext
    change (u : V)=0
    by_contra hn
    have h0 : g u u=0 := hu u
    exact (hp u hn).ne' h0
  · intro u hu
    apply Subtype.ext
    change (u : V)=0
    by_contra hn
    have h0 : g u u=0 := hu u
    exact (hp u hn).ne' h0

/-- Metric-normal vectors represent quotient classes. The map to the
dual is still the canonical quotient map, rather than metric-dependent. -/
def metricNormalPairing (Ω g : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (hbij : Function.Bijective Ω) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hg : g.IsSymm) (hp : ∀ v : V, v≠0 → 0<g v v) :
    (g.orthogonal U) ≃ₗ[ℝ] Module.Dual ℝ U :=
  (Submodule.quotientEquivOfIsCompl U (g.orthogonal U) (metric_complement g hg hp U)).symm.trans
    (quotientPairing Ω U hbij hU)

theorem metricNormalPairing_apply (Ω g : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (hbij : Function.Bijective Ω) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hg : g.IsSymm) (hp : ∀ v : V, v≠0 → 0<g v v)
    (v : g.orthogonal U) (u : U) :
    metricNormalPairing Ω g U hbij hU hg hp v u=Ω v u := rfl

/-- The complete actual quotient/metric-normal commuting diagram. -/
theorem metricNormalPairing_quotient (Ω g : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (hbij : Function.Bijective Ω) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hg : g.IsSymm) (hp : ∀ v : V, v≠0 → 0<g v v) (q : V ⧸ U) :
    metricNormalPairing Ω g U hbij hU hg hp
      (Submodule.quotientEquivOfIsCompl U (g.orthogonal U) (metric_complement g hg hp U) q)=
      quotientPairing Ω U hbij hU q := by
  change quotientPairing Ω U hbij hU
    ((Submodule.quotientEquivOfIsCompl U (g.orthogonal U) (metric_complement g hg hp U)).symm
      ((Submodule.quotientEquivOfIsCompl U (g.orthogonal U) (metric_complement g hg hp U)) q))=_
  rw [LinearEquiv.symm_apply_apply]

#print axioms quotientPairing_mk
#print axioms metric_complement
#print axioms metricNormalPairing_apply
#print axioms metricNormalPairing_quotient
end CannasHarness.Smooth.Ch09NormalLinear
