import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupFixedChart
import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupSymplecticTangent

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHW21ArbitraryFixedRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

/-- The printed arbitrary (not necessarily closed) subgroup is the
actual subgroup in every quantifier of this independent audit. The
symplectic statement is the true restriction at the local center. -/
theorem rawOriginalArbitrarySubgroupLocalFixedData (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (G : Subgroup T)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) :
    IsClosed {q : M | ∀ g : G, ψ.action g q = q} ∧
      (∀ q : M, (∀ g : G, ψ.action g q = q) ↔
        ∀ g : G.topologicalClosure, ψ.action g q = q) ∧
      let L := hw21SubgroupFixedTangent ψ G p
      (∀ v : L, (∀ u : L, Form.eval₂ w.form p v.val u.val = 0) → v = 0) ∧
      ∃ C : PartialDiffeomorph IM IM M E ∞, p ∈ C.source ∧ C p = 0 ∧
        HasMFDerivAt IM IM C p (ContinuousLinearMap.id ℝ E) ∧
        IsOpen {u : L | u.val ∈ C.target} ∧
        (∀ q ∈ C.source, (∀ g : G, ψ.action g q = q) ↔
          ∀ g : G, mfderiv IM IM (ψ.action g) p (C q) = C q) ∧
        ∃ e : {q : M // q ∈ C.source ∧ ∀ g : G, ψ.action g q = q} ≃ₜ
                {u : L // u.val ∈ C.target},
          (∀ q, (e q).val.val = C q.val) ∧
            ∀ u, (e.symm u).val = C.symm u.val.val := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := hw21SubgroupFixedTangent ψ G p
  refine ⟨hw21SubgroupFix_closed ψ G,?_,?_⟩
  · intro q
    change q ∈ hw21SubgroupFix ψ G ↔ q ∈ hw21SubgroupFix ψ G.topologicalClosure
    rw [hw21SubgroupFix_closure]
  · change (∀ v : L, (∀ u : L, Form.eval₂ w.form p v.val u.val = 0) → v = 0) ∧ _
    refine ⟨hw21OriginalSubgroupFixedTangent_nondegenerate ψ w hψ G p hp,?_⟩
    obtain ⟨C,hpC,hC0,hCJ,hC⟩ := hw21ActualArbitrarySubgroupFixedChart ψ G p hp
    refine ⟨C,hpC,hC0,hCJ,hw21FixedChartTarget_open ψ G p C,hC,?_⟩
    exact ⟨hw21FixedChartHomeomorph ψ G p C hC,fun _ => rfl,fun _ => rfl⟩

#print axioms rawOriginalArbitrarySubgroupLocalFixedData
end CannasHW21ArbitraryFixedRAW
