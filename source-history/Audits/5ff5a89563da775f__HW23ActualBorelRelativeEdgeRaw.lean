import CannasHarness.HW23ActualBorelRelativeEdge
import Mathlib.Data.Complex.Basic

/-! Audit literal signed complex-valued edge cochains on the actual pair, no stock
high-level singular cohomology assumption and no prescribed homotopy lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
namespace CannasHarness.Smooth.HW23ActualBorelRelativeEdge.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Ch17ActualKodairaThurston

theorem raw_actual_borel_relative_complex_edge_reflection
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] [PathConnectedSpace E] {ι : Type*}
    (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (A : Set (OrbitSpace G P))
    (c : KTSingularSimplex (OrbitSpace G P) 1 → ℂ)
    (hc : ∀ T : KTSingularSimplex (OrbitSpace G P) 2,
      c (ktSingularFace T 0) - c (ktSingularFace T 1) + c (ktSingularFace T 2) = 0)
    (u : BorelSpace G P E → ℂ)
    (hu : ∀ q, borelProjection G P E q ∈ A → u q = 0)
    (he : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      c ((⟨borelProjection G P E,borelProjection_continuous G P E⟩ :
        C(BorelSpace G P E,OrbitSpace G P)).comp e) =
          u (e (ktSingularVertex 1 1)) - u (e (ktSingularVertex 1 0))) :
    ∃ v : OrbitSpace G P → ℂ, (∀ b ∈ A, v b = 0) ∧
      (∀ q, u q = v (borelProjection G P E q)) ∧
      ∀ e : KTSingularSimplex (OrbitSpace G P) 1,
        c e = v (e (ktSingularVertex 1 1)) - v (e (ktSingularVertex 1 0)) := by
  obtain ⟨v,hv,hfactor,hcob⟩ :=
    actualBorelRelativeEdge_coboundary_reflect G P E opens charts covers A c hc u hu (funext he)
  exact ⟨v,hv,congrFun hfactor,congrFun hcob⟩

#print axioms raw_actual_borel_relative_complex_edge_reflection
end CannasHarness.Smooth.HW23ActualBorelRelativeEdge.Raw
